-- Prove2me | Theorems.hex_46.hex_3b.Thm_GlobalTheory_exists_mem_proj_eq_on_finset
-- name    : GlobalTheory.exists_mem_proj_eq_on_finset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:37:44.200761+00:00
-- url     : https://prove2.me/theorems/463b0b29-48ce-513f-b630-87f7c4361aa3
-- title:
--   Global Theory: exists mem proj eq on finset
-- statement:
--   The Global Theory construction uses the exists mem proj eq on finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMemProjEqOnFinset.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMemProjEqOnFinset.lean#L10-L29

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_e8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMemProjEqOnFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.exists_mem_proj_eq_on_finset {G ι : Type} [Group G] {Gv : ι → Type}
    [∀ v, Group (Gv v)] (π : ∀ v, G →* Gv v) (H : Subgroup G) (Kv : ∀ v, Subgroup (Gv v))
    (hH : ∀ v, ∀ h ∈ Kv v, ∃ g ∈ H, π v g = h ∧ ∀ w, w ≠ v → π w g = 1)
    (h : ∀ v, Gv v) (hh : ∀ v, h v ∈ Kv v) (T : Finset ι) :
    ∃ g ∈ H, (∀ v ∈ T, π v g = h v) ∧ ∀ v, v ∉ T → π v g = 1 := by sorry
