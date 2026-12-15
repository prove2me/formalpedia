-- Prove2me | Theorems.hex_31.hex_74.Thm_SpecBeyondKW_lemma_5_4
-- name    : SpecBeyondKW.lemma_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:02.219648+00:00
-- url     : https://prove2.me/theorems/3174c3df-1068-5878-907e-7b6229fcf113
-- title:
--   Lemma 5.4 — three d_TV estimates for top-k spectra under the relative error bound
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a mixed state and $\hat\rho$ the output of $\mathrm{Mix}(\mathcal A_{GPS})$ on $n$ copies of $\rho$. Fix $k\in[d]$ and let $\Pi$ be the projector onto the top $k$ eigenvectors of $\hat\rho$. When the relative error bound holds, simultaneously:
--   1. $d_{TV}(\mathrm{spec}(\rho)_{\le k},\mathrm{spec}(\hat\rho)_{\le k})\le2C(\sqrt{2kd/n}+2kd/n)$;
--   2. $d_{TV}(\mathrm{spec}(\hat\rho)_{\le k},\mathrm{spec}(\Pi\rho\Pi)_{\le k})\le2C(\sqrt{2kd/n}+2kd/n)$;
--   3. $d_{TV}(\mathrm{spec}(\rho)_{\le k},\mathrm{spec}(\Pi\rho\Pi)_{\le k})\le4C(\sqrt{2kd/n}+2kd/n)$.
--
--   Differences from the source:
--   - generalization: ρ̂ the output of Mix(A_GPS), "conditioned on the relative error bound" with the constant C of Theorem 4.8 → any Hermitian matrix ρ̂ with RelErr C n ρ ρ̂, for every constant C; reason: the proof uses only these properties; every output of Mix(A_GPS) on the event of Theorem 4.8 has them (C = 432)
--   - reading: ρ̂_{≤k} / the projector onto the top k eigenvectors, "ties settled arbitrarily" (p. 15) → the claim holds for every ordered orthonormal eigenbasis v (inside the probability event); reason: the proofs hold for every tie-breaking
--   - encoding: n copies → 0 < n; reason: the bound divides by n
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 5.4, p. 39 (PDF 39)

import Mathlib
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Lemma 5.4** (a few useful total variation distance estimates), arXiv:2607.27117v1, p. 39. Let `ρ ∈ ℂ^{d×d}`
be a mixed state, `ρ̂` Hermitian (the output of `Mix(A_GPS)` on `n` copies of `ρ`), `k ∈ [d]`, and
`Π` the projector onto the top `k` eigenvectors of `ρ̂` (for any ordered eigenbasis `v` of `ρ̂`:
ties are settled arbitrarily). When the relative error bound holds with constant `C`
(`RelErr C n ρ ρ̂`), then simultaneously, with `e = 2C(√(2kd/n) + 2kd/n)`:
(1) `d_TV(spec(ρ)_{≤k}, spec(ρ̂)_{≤k}) ≤ e`, (2) `d_TV(spec(ρ̂)_{≤k}, spec(ΠρΠ)_{≤k}) ≤ e`,
(3) `d_TV(spec(ρ)_{≤k}, spec(ΠρΠ)_{≤k}) ≤ 2e`. -/
theorem lemma_5_4 (C : ℝ) (d n : ℕ) (hn : 0 < n) (ρ ρhat : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hρhat : ρhat.IsHermitian) (hrel : RelErr C n ρ ρhat)
    (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) (v : Fin d → Fin d → ℂ)
    (hv : IsOrderedEigenbasis ρhat v) :
    let P := topProj v k
    let e : ℝ := 2 * C * (Real.sqrt (2 * k * d / n) + 2 * k * d / n)
    dTVTop k (spec ρ) (spec ρhat) ≤ e ∧ dTVTop k (spec ρhat) (spec (P * ρ * P)) ≤ e ∧
      dTVTop k (spec ρ) (spec (P * ρ * P)) ≤ 2 * e := by sorry

end SpecBeyondKW
