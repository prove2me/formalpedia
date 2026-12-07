-- Prove2me | Theorems.hex_20.hex_be.Thm_PositivityTheory_ThKCT_incM_vecMulVec
-- name    : PositivityTheory.ThKCT.incM_vecMulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:36:49.940495+00:00
-- url     : https://prove2.me/theorems/20beb819-298c-5ba4-8518-273f22bba6fe
-- title:
--   Th KCT: inc M vec Mul Vec
-- statement:
--   The Th KCT construction uses the inc M vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/ConeAB.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/ConeAB.lean#L28-L31

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_32.hex_45.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeCore
import Definitions.hex_4a.hex_86.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeLawAB
import Definitions.hex_58.hex_d8.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeAB
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKCT.incM_vecMulVec {n d : ℕ} (x : Fin n → E) (y : Fin d → E) :
    incM F (Matrix.vecMulVec x y) = Matrix.vecMulVec (incV F x) (incV F y) := by sorry
