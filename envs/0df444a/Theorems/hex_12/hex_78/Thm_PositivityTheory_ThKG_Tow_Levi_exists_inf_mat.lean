-- Prove2me | Theorems.hex_12.hex_78.Thm_PositivityTheory_ThKG_Tow_Levi_exists_inf_mat
-- name    : PositivityTheory.ThKG.Tow.Levi.exists_inf_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:14:26.27622+00:00
-- url     : https://prove2.me/theorems/1278823e-d972-5ad2-b6f2-5a22a55bff22
-- title:
--   Levi: exists inf mat
-- statement:
--   The Levi construction uses the exists inf mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/LeviAd.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/LeviAd.lean#L65-L73

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_e6.hex_81.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAlg
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKG.Tow.Levi
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKG.Tow.Levi.exists_inf_mat (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) {n : Type} [DecidableEq n]
    (z : InfinitePlace F → Matrix n n ℂ) :
    ∃ a : Matrix n n (AE F E), (∀ w, a.map (piInf (τ w)) = z w) ∧ ∀ v, a.map (compFin F E v) = 1 := by sorry
