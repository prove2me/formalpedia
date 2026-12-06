-- Prove2me | Theorems.hex_27.hex_08.Thm_PositivityTheory_Mix_Adapt_mul_y
-- name    : PositivityTheory.Mix.Adapt.mul_y
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:19:01.323088+00:00
-- url     : https://prove2.me/theorems/27082b8f-b294-59e8-9d30-8dd8725f11f5
-- title:
--   Adapt: mul y
-- statement:
--   The Adapt construction uses the mul y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/PlaneC.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/PlaneC.lean#L64-L65

import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Definitions.hex_a5.hex_90.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneC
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

theorem PositivityTheory.Mix.Adapt.mul_y (hA : A * incM F (frame H) = 1) (z : Fin d → AE F E) : A * Matrix.vecMulVec (incV F H.y) z = what₂ (0 : Matrix (Fin n₁) (Fin d) (AE F E)) 0 z := by sorry
