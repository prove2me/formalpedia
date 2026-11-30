-- Prove2me | Theorems.hex_42.hex_5e.Thm_UpperTheory_Cb_ConeDifferentials_exists_below
-- name    : UpperTheory.Cb.ConeDifferentials.exists_below
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:47.193859+00:00
-- url     : https://prove2.me/theorems/425e558a-36a8-55f2-858f-b32b7037b616
-- title:
--   Cone Differentials: exists below
-- statement:
--   The Cone Differentials construction uses the exists below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L262-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L262-L275

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]

theorem UpperTheory.Cb.ConeDifferentials.exists_below {J : Type} [Preorder J] {X : Scheme.{0}} (r : J → Set X)
    (hcov : ∀ x : X, ∃ j, x ∈ r j)
    (hdir : ∀ (x : X) j k, x ∈ r j → x ∈ r k → ∃ l, l ≤ j ∧ l ≤ k ∧ x ∈ r l)
    (y : X) (S : Finset J) (hS : ∀ j ∈ S, y ∈ r j) : ∃ l, y ∈ r l ∧ ∀ j ∈ S, l ≤ j := by sorry
