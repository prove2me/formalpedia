-- Prove2me | Theorems.hex_08.hex_31.Thm_PositivityTheory_ThKEnd_Comp_hasExp_div
-- name    : PositivityTheory.ThKEnd.Comp.hasExp_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:33:56.646181+00:00
-- url     : https://prove2.me/theorems/0831d62b-e08f-518b-a371-c438a4c700f9
-- title:
--   Comp: has Exp div
-- statement:
--   The Comp construction uses the has Exp div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/AlphaZeroOf.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/AlphaZeroOf.lean#L20-L25

import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_c2.hex_e5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_AlphaZeroOf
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKCT PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKEst

theorem PositivityTheory.ThKEnd.Comp.hasExp_div {τ : ∀ w : InfinitePlace F, EmbOver E w} {χ χ' : Chr F E} {m m' : InfinitePlace F → ℤ} (h : HasExp τ χ m)
    (h' : HasExp τ χ' m') : HasExp τ (χ / χ') (m - m') := by sorry
