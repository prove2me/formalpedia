-- Prove2me | Theorems.hex_20.hex_b7.Thm_SpecBeyondKW_lemma_6_6
-- name    : SpecBeyondKW.lemma_6_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:35.350218+00:00
-- url     : https://prove2.me/theorems/20b70ede-072e-59a3-b2d5-e9e736110161
-- title:
--   Lemma 6.6 — D_B(ΠρΠ, ρ̃_{≤k}) ≤ O(√(kd/n)) under the relative error bound
-- statement:
--   Conditioned on the relative error bound holding, $D_B(\Pi\rho\Pi,\tilde\rho_{\le k})\le O(\sqrt{kd/n})$, where $\tilde\rho=\hat\rho+\frac{2d}{n}I_d$ and $\Pi$ is the projector onto the top $k$ eigenvectors of $\tilde\rho$.
--
--   Differences from the source:
--   - generalization: ρ̂ the output of Mix(A_GPS), "conditioned on the relative error bound" with the constant C of Theorem 4.8 → any Hermitian matrix ρ̂ with ρ̂ ⪰ −(d/n)I with RelErr C n ρ ρ̂, for every constant C; reason: the proof uses only these properties; every output of Mix(A_GPS) on the event of Theorem 4.8 has them (C = 432)
--   - reading: ρ̂_{≤k} / the projector onto the top k eigenvectors, "ties settled arbitrarily" (p. 15) → the claim holds for every ordered orthonormal eigenbasis v (inside the probability event); reason: the proofs hold for every tie-breaking
--   - encoding: O(√(kd/n)) → ∀ C ≥ 1, ∃ K > 0 (depending only on C), bound K√(kd/n) for all d, n, k ≤ d, ρ, ρ̂; reason: the O(·) constant depends only on the relative-error constant (the proof gives K² = 16(C′)² + 8); C ≥ 1 is Remark 4.9
--   - encoding: n copies → 0 < n; reason: the bound divides by n
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 6.6, p. 50 (PDF 50)

import Mathlib
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr
import Definitions.hex_7f.hex_f9.Def_SpecBeyondKW_Bures

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Lemma 6.6**, arXiv:2607.27117v1, p. 50. For every `C ≥ 1` there is `K > 0` (depending only on `C`) such that:
let `ρ ∈ ℂ^{d×d}` be a mixed state and `ρ̂` Hermitian with `ρ̂ ⪰ −(d/n) I` (true for every output of
`Mix(A_GPS)` on `n` copies, purifying into `ℂ^d ⊗ ℂ^r`, `r ≤ d`), `ρ̃ = ρ̂ + (2d/n) I`, `v` an ordered
eigenbasis of `ρ̂` (hence of `ρ̃`), `k ≤ d`, and `Π` the projector onto the top `k` eigenvectors of
`ρ̃`. Conditioned on the relative error bound (with constant `C`),
`D_B(ΠρΠ, ρ̃_{≤k}) ≤ K √(kd/n)`. -/
theorem lemma_6_6 (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d n k : ℕ) (ρ ρhat : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → Fin d → ℂ),
      0 < n → QAlgorithms.IsDensityMatrix ρ → ρhat.IsHermitian →
      (ρhat + ((d / n : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef →
      RelErr C n ρ ρhat → IsOrderedEigenbasis ρhat v → k ≤ d →
      buresDist (topProj v k * ρ * topProj v k) (topPart (rhoTilde n ρhat) v k) ≤
        K * Real.sqrt (k * d / n) := by sorry

end SpecBeyondKW
