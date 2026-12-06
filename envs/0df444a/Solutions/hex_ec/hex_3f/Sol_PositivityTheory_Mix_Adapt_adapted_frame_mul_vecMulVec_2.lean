-- Prove2me | solution 2 for PositivityTheory.Mix.Adapt.adapted_frame_mul_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:44:27.208293+00:00
-- url     : https://prove2.me/submissions/633af7cb-fdee-4e8f-a3cc-7bfc688b93b0

import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Definitions.hex_a5.hex_90.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneC
import Theorems.hex_bd.hex_a2.Thm_PositivityTheory_Mix_Adapt_frame_alt
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n n₁ d : ℕ} {H : Plane E n n₁}
variable {A : Matrix (Fin n₁ ⊕ Fin 2) (Fin n) (AE F E)}
omit [NumberField E]
namespace PositivityTheory.Mix.Adapt
theorem _root_.solution (hA : A * incM F (frame H) = 1) (z : Fin d → AE F E) : A * Matrix.vecMulVec (incV F H.x) z = what₂ (0 : Matrix (Fin n₁) (Fin d) (AE F E)) z 0 := by
  rw [← frame_alt, ← Matrix.mul_assoc, hA, Matrix.one_mul]
end PositivityTheory.Mix.Adapt
