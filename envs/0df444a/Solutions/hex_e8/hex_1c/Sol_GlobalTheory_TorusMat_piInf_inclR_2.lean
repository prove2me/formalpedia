-- Prove2me | solution 2 for GlobalTheory.TorusMat.piInf_inclR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:03:20.060679+00:00
-- url     : https://prove2.me/submissions/b14edf46-0699-4204-b794-f5e683d04fd9

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIInfScaleMul
import Definitions.hex_4a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementActsOnFrameColumns
import Theorems.hex_c3.hex_b0.Thm_GlobalTheory_KLeviReal_piInf_incl_real
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TorusMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {w : InfinitePlace F} (τ : EmbOver E w) (x : E) :
    piInf τ (inclR (F := F) (AF F) x) = τ.1 x := by
  first
  | exact (GlobalTheory.KLeviReal.piInf_incl_real τ x)
  | (intros; exact (GlobalTheory.KLeviReal.piInf_incl_real τ x))
  | (apply GlobalTheory.KLeviReal.piInf_incl_real <;> first | assumption | infer_instance)
