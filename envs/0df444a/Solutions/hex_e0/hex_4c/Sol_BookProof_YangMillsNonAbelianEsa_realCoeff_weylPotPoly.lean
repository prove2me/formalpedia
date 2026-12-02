-- Prove2me | solution 1 for BookProof.YangMillsNonAbelianEsa.realCoeff_weylPotPoly
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:59:33.945497+00:00
-- url     : https://prove2.me/submissions/3035b0c3-9e37-4c12-88d7-78b62c248e34

import Definitions.hex_59.hex_7b.Def_ChapterYangMillsNonAbelianEsa
set_option autoImplicit false
noncomputable section
open MvPolynomial BookProof.YangMillsHermite BookProof.YangMillsNonAbelianEsa
variable {d r : ℕ}
theorem solution {Φ : Fin r → MvPolynomial (Fin d) ℂ} (hΦ : ∀ j, RealCoeff (Φ j)) :
    RealCoeff (weylPotPoly Φ) := by
  unfold RealCoeff starP at hΦ ⊢
  simp [weylPotPoly, hΦ]
