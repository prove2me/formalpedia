-- Prove2me | Theorems.hex_2d.hex_bf.Thm_GroundTheory_Automorphic_RestrictedAddHaar_sec_mem_box
-- name    : GroundTheory.Automorphic.RestrictedAddHaar.sec_mem_box
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:44:18.235146+00:00
-- url     : https://prove2.me/theorems/2dbf405d-1897-4b33-8a4d-fef8d40a73b7
-- title:
--   Restricted Add Haar: sec mem box
-- statement:
--   The Restricted Add Haar construction uses the sec mem box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L96-L99

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_fe.hex_bd.Thm_GroundTheory_Automorphic_RestrictedHaar_sec_mem_box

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

theorem GroundTheory.Automorphic.RestrictedAddHaar.sec_mem_box (T : Finset ι) (a : (i : T) → G i) : sec C T a ∈ box C T := by sorry
