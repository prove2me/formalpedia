-- Prove2me | solution 2 for GlobalTheory.NormModule.modu_norm_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:44:22.324809+00:00
-- url     : https://prove2.me/submissions/d88114bd-1c86-4b13-876e-46a7a4b833dc

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_82.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAdelesHaarMeasureCovolumeOne
import Definitions.hex_ec.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CountableOfNumberField
import Definitions.hex_7e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicModuleNormRationalUnitEqOne
import Theorems.hex_65.hex_e7.Thm_GlobalTheory_NormModule_norm_inclR
import Theorems.hex_1b.hex_b5.Thm_GlobalTheory_NormModule_modu_rat
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
open MeasureTheory
namespace GlobalTheory.NormModule
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (u : (AE F E)ˣ) (z : E), (u : AE F E) = inclR (AF F) z → (adeleClass F).modu (Units.map (Algebra.norm (AF F) : AE F E →* AF F) u) = 1 := by
  intro F E _ _ _ _ _ u z hu
  apply GlobalTheory.NormModule.modu_rat F _ (Algebra.norm F z)
  rw [Units.coe_map, hu, GlobalTheory.NormModule.norm_inclR]
end GlobalTheory.NormModule
