-- Prove2me | Theorems.hex_36.hex_f6.Thm_GroundTheory_LocalField_finrank_invariants_charRep_comp
-- name    : GroundTheory.LocalField.finrank_invariants_charRep_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:31:25.668332+00:00
-- url     : https://prove2.me/theorems/36f6ae7b-389d-5f85-a705-5f02e1054059
-- title:
--   Local Field: finrank invariants char Rep comp
-- statement:
--   The Local Field construction uses the finrank invariants char Rep comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L97-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L97-L115

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {G : Type*} [Group G]
open Classical

theorem GroundTheory.LocalField.finrank_invariants_charRep_comp (ψ : G →* ℂˣ) (S : Subgroup G) :
    finrank ℂ (Representation.invariants ((charRep ψ).comp S.subtype)) = if S ≤ ψ.ker then 1 else 0 := by sorry
