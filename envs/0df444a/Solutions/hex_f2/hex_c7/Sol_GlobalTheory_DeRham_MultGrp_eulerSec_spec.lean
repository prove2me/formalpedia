-- Prove2me | solution 1 for GlobalTheory.DeRham.MultGrp.eulerSec_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:03:23.82198+00:00
-- url     : https://prove2.me/submissions/edfdd111-d972-4d19-bfc2-1eaa05e8edd4

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_23.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormPrimNeZero
import Theorems.hex_d1.hex_9c.Thm_GlobalTheory_DeRham_MultGrp_eulerSec_single
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.Diag MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham GlobalTheory.DeRham.MultGrp
variable {R : Type} [CommRing R]
namespace GlobalTheory.DeRham.MultGrp
theorem _root_.solution (b : AddMonoidAlgebra R (ULift.{0} ℤ)) :
    (eulerSec R b).fst = b ∧ (eulerSec R b).snd.coeff 0 = 0 := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single x r =>
    rw [(eulerSec_single x r).1, (eulerSec_single x r).2]
    refine ⟨rfl, ?_⟩
    by_cases h : x = 0
    · subst h; simp
    · simp [h]
end GlobalTheory.DeRham.MultGrp
