-- Prove2me | solution 1 for GlobalTheory.HeightCounting.FormsSpan.eLop_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:38.347758+00:00
-- url     : https://prove2.me/submissions/08e7d483-d9b4-4cb1-a8dc-5a79364c43e8

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_1c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCentralGroupAlgebraIdempotentUniversal
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistSideFormsLeSpanGoodLiftForms
import Theorems.hex_ab.hex_90.Thm_GlobalTheory_HeightCounting_FormsSpan_opL_of
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsSpan
variable (D : D7) (S : RatDat D.ntw)
attribute [local instance] finiteLevelGroupFintype
variable {D S}
namespace GlobalTheory.HeightCounting.FormsSpan
theorem _root_.solution (he : EIdem D) (j : ℕ) (g : G0g D.nd) (x : S.WL j) :
    opL D S j (eL D) (actL D S j g x) = actL D S j g (opL D S j (eL D) x) := by
  rw [← opL_of D S j g, ← Module.End.mul_apply, ← map_mul, he.2 g, map_mul, Module.End.mul_apply]
end GlobalTheory.HeightCounting.FormsSpan
