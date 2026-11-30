-- Prove2me | Theorems.hex_41.hex_2a.Thm_GroundTheory_Automorphic_RestrictedAddHaar_exists_mem_box
-- name    : GroundTheory.Automorphic.RestrictedAddHaar.exists_mem_box
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:47:56.534217+00:00
-- url     : https://prove2.me/theorems/412af69c-3d7f-5ce9-8369-bc8dea7ede45
-- title:
--   Restricted Add Haar: exists mem box
-- statement:
--   The Restricted Add Haar construction uses the exists mem box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L38-L42

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_d2.hex_48.Thm_GroundTheory_Automorphic_RestrictedHaar_exists_mem_box

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedAddHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)] (C : ∀ i, AddSubgroup (G i))

theorem GroundTheory.Automorphic.RestrictedAddHaar.exists_mem_box (x : Πʳ i, [G i, (C i : Set (G i))]) : ∃ T : Finset ι, x ∈ box C T := by sorry
