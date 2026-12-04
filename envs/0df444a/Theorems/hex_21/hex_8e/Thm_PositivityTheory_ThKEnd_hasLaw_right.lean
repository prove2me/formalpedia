-- Prove2me | Theorems.hex_21.hex_8e.Thm_PositivityTheory_ThKEnd_hasLaw_right
-- name    : PositivityTheory.ThKEnd.hasLaw_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:33:54.880971+00:00
-- url     : https://prove2.me/theorems/218e2ae1-0771-5835-a0e9-d6eb516a4d43
-- title:
--   Th KEnd: has Law right
-- statement:
--   The Th KEnd construction uses the has Law right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L36-L37

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}

theorem PositivityTheory.ThKEnd.hasLaw_right {χ : Chr F E} {z : ℝ} {T : UA σ W.J → ℂ} (h : HasLaw W₁ H' χ z T) (k : UA σ W.J) :
    HasLaw W₁ H' χ z fun x => T (x * k) := by sorry
