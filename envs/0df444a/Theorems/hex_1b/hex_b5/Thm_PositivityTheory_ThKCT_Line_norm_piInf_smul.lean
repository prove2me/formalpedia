-- Prove2me | Theorems.hex_1b.hex_b5.Thm_PositivityTheory_ThKCT_Line_norm_piInf_smul
-- name    : PositivityTheory.ThKCT.Line.norm_piInf_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:08:43.884149+00:00
-- url     : https://prove2.me/theorems/1bb56885-7e2b-5275-aa4b-d001f601ed51
-- title:
--   Line: norm pi Inf smul
-- statement:
--   The Line construction uses the norm pi Inf smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/NormPiInfSmul.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/NormPiInfSmul.lean#L59-L66

import Definitions.hex_af.hex_c1.Def_Development_WeilBound_ThetaLifts_SmallCones_SliceAd
import Definitions.hex_74.hex_6c.Def_Development_WeilBound_ThetaLifts_SmallCones_IdeleTop
import Definitions.hex_58.hex_ff.Def_Development_WeilBound_ThetaLifts_SmallCones_NormPiInfSmul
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
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Line
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField.mixedEmbedding
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.HeisSchA PositivityTheory.ThKCT.Ad PositivityTheory.ThKEst
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d n₁ d₁ : ℕ}

theorem PositivityTheory.ThKCT.Line.norm_piInf_smul (h : IsCMExt F E σ) {w : InfinitePlace F} (t : EmbOver E w) (y : AF F) (β : AE F E) :
    ‖piInf t (y • β)‖ = normAtPlace w (evI F y) * ‖piInf t β‖ := by sorry
