-- Prove2me | solution 1 for GlobalTheory.T.adele_vector_haar_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:45:41.645826+00:00
-- url     : https://prove2.me/submissions/9fdc00f2-ec1f-4296-bb6c-855ef8a8dbb7

import Mathlib
import Definitions.hex_f2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleVectorHaarExists
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_82.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleVectorHaarExistsStatement
import Theorems.hex_a9.hex_b2.Thm_GlobalTheory_AdelicHaarCoord_exists_addHaar_borel
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d : ℕ),
    ∃ μ : @Measure (Fin d → AE F E) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ := by
  first | exact @GlobalTheory.AdelicHaarCoord.exists_addHaar_borel | exact GlobalTheory.AdelicHaarCoord.exists_addHaar_borel | (intros; apply GlobalTheory.AdelicHaarCoord.exists_addHaar_borel <;> assumption)
end _root_.GlobalTheory.T
