-- Prove2me | Theorems.hex_21.hex_14.Thm_GroundTheory_Automorphic_RestrictedHaar_continuous_proj
-- name    : GroundTheory.Automorphic.RestrictedHaar.continuous_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:18.231955+00:00
-- url     : https://prove2.me/theorems/2114e988-2832-59f6-8013-1828cdc755c2
-- title:
--   Restricted Haar: continuous proj
-- statement:
--   The Restricted Haar construction uses the continuous proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L138-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L138-L139

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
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
open GroundTheory.Automorphic.RestrictedHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (C : ∀ i, Subgroup (G i))
variable [∀ i, TopologicalSpace (G i)]

theorem GroundTheory.Automorphic.RestrictedHaar.continuous_proj (T : Finset ι) : Continuous (proj C T) := by sorry
