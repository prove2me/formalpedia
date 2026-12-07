-- Prove2me | solution 2 for P2M_GlobalTheory_RatCoord_incM_smul__ca8d4175ccab
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:08:53.624334+00:00
-- url     : https://prove2.me/submissions/485dd41a-650a-4614-95c9-36af9ff4cea5

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_42.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticModelRationalCoordinates
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_MixedLagrX_incM_smul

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
noncomputable section
open GlobalTheory GlobalTheory.RatCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {m k : Type} (c : F) (x : Matrix m k E) :
    incM F (c • x) = algebraMap F (AF F) c • incM F x := by
  first
  | exact (GlobalTheory.MixedLagrX.incM_smul c x)
  | (intros; exact (GlobalTheory.MixedLagrX.incM_smul c x))
  | (apply GlobalTheory.MixedLagrX.incM_smul <;> first | assumption | infer_instance)
