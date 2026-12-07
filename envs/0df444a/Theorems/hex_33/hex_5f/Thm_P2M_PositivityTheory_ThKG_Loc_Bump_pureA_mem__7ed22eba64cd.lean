-- Prove2me | Theorems.hex_33.hex_5f.Thm_P2M_PositivityTheory_ThKG_Loc_Bump_pureA_mem__7ed22eba64cd
-- name    : P2M_PositivityTheory_ThKG_Loc_Bump_pureA_mem__7ed22eba64cd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:52:27.673549+00:00
-- url     : https://prove2.me/theorems/335fc56d-f079-5c28-bc66-e4f73343cf3c
-- title:
--   P2 M Positivity Theory Th KG Loc Bump pure A mem  7ed22eba64cd: P2 M Positivity Theory Th KG Loc Bump pure A mem  7ed22eba64cd
-- statement:
--   The P2 M Positivity Theory Th KG Loc Bump pure A mem  7ed22eba64cd construction uses the P2 M Positivity Theory Th KG Loc Bump pure A mem  7ed22eba64cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SliceMain.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SliceMain.lean#L17-L18

import Definitions.hex_d9.hex_50.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceLine
import Definitions.hex_ac.hex_0d.Def_Development_WeilBound_ThetaLifts_FrameEstimates_GrpTop
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsMaximalCompactInfinite
import Definitions.hex_70.hex_35.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKCT PositivityTheory.ThKF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_ThKG_Loc_Bump_pureA_mem__7ed22eba64cd {κ : Type} [Fintype κ] (f : SInf F κ) {g : (κ → Af F) → ℂ} (hg : g ∈ SB (κ → Af F)) : pureA F f g ∈ schA F κ := by sorry

alias «PositivityTheory».«ThKG».«Loc».«Bump».«pureA_mem'» := P2M_PositivityTheory_ThKG_Loc_Bump_pureA_mem__7ed22eba64cd
