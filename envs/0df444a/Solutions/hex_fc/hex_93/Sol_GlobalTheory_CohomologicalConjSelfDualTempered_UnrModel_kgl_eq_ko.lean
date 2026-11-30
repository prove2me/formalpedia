-- Prove2me | solution 1 for GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel.kgl_eq_ko
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:56:48.089131+00:00
-- url     : https://prove2.me/submissions/659f4024-ef43-4cf4-8830-cff36ddb3828

import Mathlib
import Definitions.hex_45.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CohomologicalCsdTemperedUnrOfFull
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_66.hex_66.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedGLOfHasSatGL
import Theorems.hex_da.hex_e0.Thm_GlobalTheory_CohomologicalConjSelfDualTempered_UnrModel_mem_integer_iff
import Theorems.hex_09.hex_39.Thm_GlobalTheory_CohomologicalConjSelfDualTempered_UnrModel_range_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CohomologicalConjSelfDualTempered GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
namespace GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel
theorem _root_.solution (n : ℕ) : GlobalTheory.LFun.KGL w n = GlobalTheory.SplitWeil.KO (w.adicCompletion E) (Fin n) :=
  range_eq (SetLike.ext fun x => mem_integer_iff w x) n
end GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel
