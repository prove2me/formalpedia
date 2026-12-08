-- Prove2me | Theorems.hex_15.hex_76.Thm_DeFinettiAnyDist_lemma_7
-- name    : DeFinettiAnyDist.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:18.598811+00:00
-- url     : https://prove2.me/theorems/15765252-2211-5be4-ac74-36d37ef38383
-- title:
--   Lemma 7 — constrained analogue of Lemma 2 with operator coefficients $L_j$
-- statement:
--   **Lemma 7.** Setting of Section 5.3: $d_A,d_B\ge1$, $E\simeq AB$; $\mathcal N^{(n)}\in\mathrm{CPTP}(A'^n,B^n)$ is permutation-covariant (60) and no-signalling (61); $|\Psi^{(n)}\rangle\in\operatorname{Sym}^n(ABE)$ is any symmetric purification of its Choi state $J^{(n)}$ ($\operatorname{Tr}_{E^n}\Psi^{(n)}=J^{(n)}$); $J^{(k)}$ is the Choi state of the reduced channel (59) on $(A'B)^k$; $\Psi^{(k)}_{\hat\phi}$ is the postselected operator (110); integrals over $\mathcal P_{ABE}(\tau_A)$ are as in (98). For every $0\le j\le k\le n$, let $a_{nk}>0$ and $L_j\in\mathcal L(A^k)$ be defined as in (102) and (103). Then
--   $$\frac1{a_{nk}}\int_{\mathcal P_{ABE}(\tau_A)}\operatorname{Tr}_{E^k}[\Pi^{(k)}_{\hat\phi,j}\Psi^{(k)}_{\hat\phi}]\,d\hat\phi=(L_j\otimes\mathbb 1_{B^k})J^{(k)},\qquad(111)$$
--   $$\frac1{a_{nk}}\int_{\mathcal P_{ABE}(\tau_A)}\operatorname{Tr}_{E^k}[\Psi^{(k)}_{\hat\phi}\Pi^{(k)}_{\hat\phi,j}]\,d\hat\phi=J^{(k)}(L_j\otimes\mathbb 1_{B^k}),\qquad(112)$$
--   $$\frac1{a_{nk}}\int_{\mathcal P_{ABE}(\tau_A)}\operatorname{Tr}_{E^k}\Psi^{(k)}_{\hat\phi}\,d\hat\phi=J^{(k)}.\qquad(113)$$
--
--   Differences from the source:
--   - encoding: integrals over 𝒫_ABE(τ_A) with the measure dφ̂ of (98) → integrals ∫ f((𝟙 ⊗ U)φ̂_0) dU against a Haar measure on U(BE), for every reference φ̂_0 ∈ 𝒫_ABE(τ_A); reason: this is definition (98) verbatim; the paper notes it is independent of φ̂_0, so stating it for every φ̂_0 is the same
--   - encoding: a_nk and L_j defined with an arbitrary fixed ψ̂ ∈ 𝒫_ABE(τ_A) → `aCoef`/`LCoef` take ψ̂ as an argument and the statement holds for every ψ̂ ∈ 𝒫_ABE(τ_A); reason: the paper fixes an arbitrary ψ̂ and shows the quantities do not depend on it (102), (105)
--   - encoding: E ≃ AB, ABE → E = Fin d_A × Fin d_B, ABE indexed by Fin d_A × (Fin d_B × (Fin d_A × Fin d_B)) (R = BE); reason: Section 5.2 setup, p. 22
--   - encoding: the normalized Haar (unitarily invariant) measure dφ on pure states / dU on U(·) → any probability measure with the invariance property (`IsUniformPure`, `IsHaarUnitary`); reason: these invariant probability measures exist and are unique, so quantifying over them is the same as using the Haar measure
--   - encoding: CPTP(A, B), measure on CPTP(A, B), ∫ Φ^{⊗k} dν(Φ) → the published `MatrixMap` with `IsCompletelyPositive ∧ IsTracePreserving`; the Borel structure induced by the Choi matrix; `mixMap` defined on matrix units with `MapIntegrable`; reason: a linear map is determined by its values on matrix units, and the Choi map is a linear bijection, so this is the Borel structure of the finite-dimensional topology and the Bochner integral of the maps
--   - encoding: Tr_{n−k} traces out n − k of the n systems → `ptraceLast` traces out the last n − k sites; reason: the paper fixes positions k+1, …, n in (58)-(59); under permutation invariance the choice does not matter
--   - encoding: |Ψ^(n)⟩ 'a symmetric purification of J^(n)' (Section 5.2 setup) → a universally quantified unit vector Ψ with U^πΨ = Ψ and Tr_{E^n}|Ψ⟩⟨Ψ| = J^(n) (`IsSymPurif`); reason: the lemma holds for every such purification; its existence is a quoted fact used only in the proofs of the theorems
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Lemma 7, p. 29

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_d6.hex_7f.Def_DeFinettiAnyDist_Channels
import Definitions.hex_7c.hex_96.Def_DeFinettiAnyDist_PureSetting
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Lemma 7** (arXiv:2609.40343v1, Lemma 7, p. 29). Setting of Section 5.3: `A = ℂ^{d_A}`,
`B = ℂ^{d_B}`, `E ≃ AB`; `𝒩^{(n)} ∈ CPTP(A'^n, B^n)` permutation-covariant (60) and no-signalling
(61); `|Ψ^{(n)}⟩ ∈ Sym^n(ABE)` a symmetric purification of its Choi state `J^{(n)}`
(`Tr_{E^n} Ψ^{(n)} = J^{(n)}`); `J^{(k)}` the Choi state of the reduced channel (59) on `(A'B)^k`;
`Ψ^{(k)}_φ̂` the postselected operator (110); integrals over `𝒫_{ABE}(τ_A)` as in (98) (Haar `dU`
on `U(BE)`, reference `φ̂_0 ∈ 𝒫_{ABE}(τ_A)`); `a_{nk}`, `L_j` as in (102)-(103) for a fixed
`ψ̂ ∈ 𝒫_{ABE}(τ_A)`. For every `0 ≤ j ≤ k ≤ n`,
`(1/a_{nk}) ∫ Tr_{E^k}[Π^{(k)}_{φ̂,j} Ψ^{(k)}_φ̂] dφ̂ = (L_j ⊗ 𝟙_{B^k}) J^{(k)}` (111),
`(1/a_{nk}) ∫ Tr_{E^k}[Ψ^{(k)}_φ̂ Π^{(k)}_{φ̂,j}] dφ̂ = J^{(k)} (L_j ⊗ 𝟙_{B^k})` (112),
`(1/a_{nk}) ∫ Tr_{E^k} Ψ^{(k)}_φ̂ dφ̂ = J^{(k)}` (113). -/
theorem lemma_7 (dA dB n k j : ℕ) (hdA : 1 ≤ dA) (hdB : 1 ≤ dB) (hjk : j ≤ k) (hkn : k ≤ n)
    (N : MatrixMap (Fin n → Fin dA) (Fin n → Fin dB) ℂ) (hN : IsChannel N)
    (hcov : IsPermCovariant N) (hns : IsNoSignalling N)
    (Ψ : (Fin n → Fin dA × (Fin dB × (Fin dA × Fin dB))) → ℂ) (hΨ : IsSymPurif N Ψ)
    (μU : Measure (Matrix.unitaryGroup (Fin dB × (Fin dA × Fin dB)) ℂ)) (hμU : IsHaarUnitary μU)
    (φ0 ψ : Fin dA × (Fin dB × (Fin dA × Fin dB)) → ℂ) (hφ0 : IsPurifTau φ0) (hψ : IsPurifTau ψ) :
    ((aCoef μU φ0 ψ n k : ℂ)⁻¹ • matInt μU (fun U =>
        trE (defectProj k j (liftU U φ0) * postsel hkn (proj Ψ) (liftU U φ0))) =
      kronSitesProd (LCoef μU φ0 ψ n k j) 1 * choiSites (reducedChannel hkn N)) ∧
    ((aCoef μU φ0 ψ n k : ℂ)⁻¹ • matInt μU (fun U =>
        trE (postsel hkn (proj Ψ) (liftU U φ0) * defectProj k j (liftU U φ0))) =
      choiSites (reducedChannel hkn N) * kronSitesProd (LCoef μU φ0 ψ n k j) 1) ∧
    ((aCoef μU φ0 ψ n k : ℂ)⁻¹ • matInt μU (fun U => trE (postsel hkn (proj Ψ) (liftU U φ0))) =
      choiSites (reducedChannel hkn N)) := by sorry

end DeFinettiAnyDist
