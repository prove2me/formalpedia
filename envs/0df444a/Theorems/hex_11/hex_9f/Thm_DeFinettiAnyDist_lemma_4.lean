-- Prove2me | Theorems.hex_11.hex_9f.Thm_DeFinettiAnyDist_lemma_4
-- name    : DeFinettiAnyDist.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:21.333039+00:00
-- url     : https://prove2.me/theorems/119fcff2-3969-5e10-82bc-c2ef371bcd5b
-- title:
--   Lemma 4 — fixed-marginal Haar moment identity with operator coefficient $K_{A^m}$
-- statement:
--   **Lemma 4.** Let $A$ and $R$ be finite-dimensional Hilbert spaces with $d_A\le d_R$. Fix a basis and let $|\theta\rangle_{AR}:=\sum_{i=1}^{d_A}|i\rangle_A|i\rangle_R$, and let $dU$ be the Haar measure on $U(R)$. For $m\in\mathbb N$, let $P^{(m)}_{\mathrm{sym}}$ be the projection onto $\operatorname{Sym}^m(AR)$ and define $K_{A^m}:=(\operatorname{Tr}_{R^m}P^{(m)}_{\mathrm{sym}})^{-1}>0$. Then
--   $$\int_{U(R)}\big[(\mathbb 1_A\otimes U_R)|\theta\rangle\langle\theta|_{AR}(\mathbb 1_A\otimes U_R^\dagger)\big]^{\otimes m}dU=(K_{A^m}\otimes\mathbb 1_{R^m})P^{(m)}_{\mathrm{sym}}=P^{(m)}_{\mathrm{sym}}(K_{A^m}\otimes\mathbb 1_{R^m}).\qquad(76)$$
--   Consequently, for any pure state $|\phi\rangle_{AR}$ and $\phi_A:=\operatorname{Tr}_R|\phi\rangle\langle\phi|_{AR}$,
--   $$\int_{U(R)}\big[(\mathbb 1_A\otimes U_R)|\phi\rangle\langle\phi|_{AR}(\mathbb 1_A\otimes U_R^\dagger)\big]^{\otimes m}dU=(\phi_A^{\otimes m}K_{A^m}\otimes\mathbb 1_{R^m})P^{(m)}_{\mathrm{sym}}.\qquad(77)$$
--   The claim $K_{A^m}>0$ is stated as: $\operatorname{Tr}_{R^m}P^{(m)}_{\mathrm{sym}}$ is positive definite (so invertible) and $K_{A^m}$ is positive definite.
--
--   Differences from the source:
--   - encoding: 'fix a basis', |θ⟩ = Σ_{i≤d_A}|i⟩_A|i⟩_R → A = ℂ^{d_A}, R = ℂ^{d_R} with standard bases; |i⟩_R the i-th basis vector of R; reason: any choice of bases gives the same statement up to a unitary on R, which the Haar integral absorbs
--   - encoding: the normalized Haar (unitarily invariant) measure dφ on pure states / dU on U(·) → any probability measure with the invariance property (`IsUniformPure`, `IsHaarUnitary`); reason: these invariant probability measures exist and are unique, so quantifying over them is the same as using the Haar measure
--   - encoding: (AR)^⊗m and A^m ⊗ R^m → sites `Fin m → A × R`, regrouped by `kronSitesProd` / `ptraceSitesR`; reason: the same tensor-factor bookkeeping
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Lemma 4, p. 23

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Lemma 4** (arXiv:2609.40343v1, Lemma 4, p. 23). Let `A = ℂ^{d_A}`, `R = ℂ^{d_R}` with
`d_A ≤ d_R`, `|θ⟩_{AR} = Σ_{i=1}^{d_A} |i⟩_A|i⟩_R`, `dU` the Haar measure on `U(R)`, `m ∈ ℕ`,
`P^{(m)}_sym` the projection onto `Sym^m(AR)` and `K_{A^m} := (Tr_{R^m} P^{(m)}_sym)^{-1} > 0`. Then
`∫_{U(R)} [(𝟙_A ⊗ U_R)|θ⟩⟨θ|(𝟙_A ⊗ U_R†)]^{⊗m} dU = (K_{A^m} ⊗ 𝟙_{R^m}) P^{(m)}_sym
  = P^{(m)}_sym (K_{A^m} ⊗ 𝟙_{R^m})` (76), and for every pure `|φ⟩_{AR}` with `φ_A = Tr_R |φ⟩⟨φ|`,
`∫_{U(R)} [(𝟙_A ⊗ U_R)|φ⟩⟨φ|(𝟙_A ⊗ U_R†)]^{⊗m} dU = (φ_A^{⊗m} K_{A^m} ⊗ 𝟙_{R^m}) P^{(m)}_sym` (77). -/
theorem lemma_4 (dA dR m : ℕ) (hdim : dA ≤ dR)
    (μU : Measure (Matrix.unitaryGroup (Fin dR) ℂ)) (hμU : IsHaarUnitary μU) :
    (ptraceSitesR (symProj (Fin dA × Fin dR) m)).PosDef ∧
    (KOp (Fin dA) (Fin dR) m).PosDef ∧
    matInt μU (fun U => tpow m (proj (liftU U (thetaVec dA dR)))) =
      kronSitesProd (KOp (Fin dA) (Fin dR) m) 1 * symProj (Fin dA × Fin dR) m ∧
    kronSitesProd (KOp (Fin dA) (Fin dR) m) 1 * symProj (Fin dA × Fin dR) m =
      symProj (Fin dA × Fin dR) m * kronSitesProd (KOp (Fin dA) (Fin dR) m) 1 ∧
    ∀ φ : Fin dA × Fin dR → ℂ, IsUnitVec φ →
      matInt μU (fun U => tpow m (proj (liftU U φ))) =
        kronSitesProd (tpow m (ptraceR (proj φ)) * KOp (Fin dA) (Fin dR) m) 1 *
          symProj (Fin dA × Fin dR) m := by sorry

end DeFinettiAnyDist
