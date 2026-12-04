-- Prove2me | Theorems.hex_3d.hex_72.Thm_PositivityTheory_RL_frame_iff
-- name    : PositivityTheory.RL.frame_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:59:37.630638+00:00
-- url     : https://prove2.me/theorems/3d726295-c498-5c91-a70d-596cf4e05dab
-- title:
--   RL: frame iff
-- statement:
--   The RL construction uses the frame iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLines.lean#L233-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLines.lean#L233-L253

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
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
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL
variable {R S : ℕ} {β : Type} [Fintype β] [DecidableEq β]

theorem PositivityTheory.RL.frame_iff {M : Matrix β β ℂ} {C : Matrix β (Ix R S) ℂ} (hC : IsFrame M C) {g : Matrix β β ℂ} {h : Mat R S}
    (hg : g * C = C * h) : gᵀ * M * g.map star = M ↔ hᴴ * Jm R S * h = Jm R S := by sorry
