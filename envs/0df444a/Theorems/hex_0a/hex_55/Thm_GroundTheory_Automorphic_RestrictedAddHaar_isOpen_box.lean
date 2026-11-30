-- Prove2me | Theorems.hex_0a.hex_55.Thm_GroundTheory_Automorphic_RestrictedAddHaar_isOpen_box
-- name    : GroundTheory.Automorphic.RestrictedAddHaar.isOpen_box
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:32:36.712105+00:00
-- url     : https://prove2.me/theorems/0a55a9d2-ccd3-4e57-9c71-1331ef284817
-- title:
--   Restricted Add Haar: is Open box
-- statement:
--   The Restricted Add Haar construction uses the is Open box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L110-L113

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_84.hex_93.Thm_GroundTheory_Automorphic_RestrictedHaar_isOpen_box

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
variable [∀ i, TopologicalSpace (G i)]

theorem GroundTheory.Automorphic.RestrictedAddHaar.isOpen_box (hCo : ∀ i, IsOpen (C i : Set (G i))) (T : Finset ι) :
    IsOpen (box C T : Set (Πʳ i, [G i, (C i : Set (G i))])) := by sorry
