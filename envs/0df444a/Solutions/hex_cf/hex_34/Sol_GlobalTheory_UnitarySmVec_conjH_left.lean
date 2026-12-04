-- Prove2me | solution 1 for GlobalTheory.UnitarySmVec.conjH_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:23:43.705873+00:00
-- url     : https://prove2.me/submissions/da157656-1115-4fb4-b509-295aa5cd301f

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitarySmVec
open Filter Topology
variable {n : ℕ} {Hm : Mt n}
namespace GlobalTheory.UnitarySmVec
theorem _root_.solution (hH : Hmᴴ = Hm) (hu : IsUnit Hm.det) (Z : Mt n) : (conjH Hm Z)ᴴ * Hm = -(Hm * Z) := by
  rw [conjH, conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_nonsing_inv, hH, neg_mul, mul_assoc, mul_assoc, nonsing_inv_mul _ hu, mul_one]
end GlobalTheory.UnitarySmVec
