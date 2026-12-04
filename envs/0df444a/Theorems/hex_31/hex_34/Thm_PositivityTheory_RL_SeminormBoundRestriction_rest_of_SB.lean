-- Prove2me | Theorems.hex_31.hex_34.Thm_PositivityTheory_RL_SeminormBoundRestriction_rest_of_SB
-- name    : PositivityTheory.RL.SeminormBoundRestriction.rest_of_SB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:03:13.08782+00:00
-- url     : https://prove2.me/theorems/31340f41-fee5-5602-b578-212c8ed68486
-- title:
--   Seminorm Bound Restriction: rest of SB
-- statement:
--   The Seminorm Bound Restriction construction uses the rest of SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLActs.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLActs.lean#L78-L84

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

theorem PositivityTheory.RL.SeminormBoundRestriction.rest_of_SB (f : SInf F κ) {g : (κ → Af F) → ℂ} (hg : g ∈ SB (κ → Af F)) :
    Rest (evI F) f (fun x => g fun i => (x i).2) := by sorry
