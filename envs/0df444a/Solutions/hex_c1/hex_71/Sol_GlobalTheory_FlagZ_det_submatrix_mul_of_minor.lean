-- Prove2me | solution 1 for GlobalTheory.FlagZ.det_submatrix_mul_of_minor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:04:34.193652+00:00
-- url     : https://prove2.me/submissions/20024019-39be-4876-9882-d0251efb239e

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Theorems.hex_45.hex_f5.Thm_GlobalTheory_det_submatrix_mul_eq_sum_minors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagZ
namespace GlobalTheory.FlagZ
theorem _root_.solution {N : ℕ} {A : Type} [CommRing A] (M g h : Matrix (Fin N) (Fin N) A) (l : Fin (N + 1))
    (u : A) (hu : ∀ I, minor h l I = u * minor g l I) (r : Fin l → Fin N) :
    ((M * h).submatrix r (Fin.castLE l.is_le)).det = u * ((M * g).submatrix r (Fin.castLE l.is_le)).det := by
  rw [det_submatrix_mul_eq_sum_minors, det_submatrix_mul_eq_sum_minors, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have := hu I
  rw [minor, minor] at this
  rw [this]
  ring
end GlobalTheory.FlagZ
