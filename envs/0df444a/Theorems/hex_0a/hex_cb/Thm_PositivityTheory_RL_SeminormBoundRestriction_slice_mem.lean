-- Prove2me | Theorems.hex_0a.hex_cb.Thm_PositivityTheory_RL_SeminormBoundRestriction_slice_mem
-- name    : PositivityTheory.RL.SeminormBoundRestriction.slice_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:34:47.445996+00:00
-- url     : https://prove2.me/theorems/0acbc8a3-5f02-57e8-8e48-016ab6d7d641
-- title:
--   Seminorm Bound Restriction: slice mem
-- statement:
--   The Seminorm Bound Restriction construction uses the slice mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLActs.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLActs.lean#L47-L60

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.SeminormBoundRestriction
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.RL.SeminormBoundRestriction.slice_mem {Φ : (κ → AF F) → ℂ} (h : Φ ∈ schA F κ) (a : κ → mixedEmbedding.mixedSpace F) :
    (fun y => Φ (pt a y)) ∈ SB (κ → Af F) := by sorry
