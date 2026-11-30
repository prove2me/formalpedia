-- Prove2me | Theorems.hex_2c.hex_55.Thm_LateralTheory_E_PrimitiveRootLocalization_adjoinRoot_nontrivial
-- name    : LateralTheory.E.PrimitiveRootLocalization.adjoinRoot_nontrivial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:31.491597+00:00
-- url     : https://prove2.me/theorems/2c557077-ccd6-5ce2-acdd-99b256e08b58
-- title:
--   Primitive Root Localization: adjoin Root nontrivial
-- statement:
--   The Primitive Root Localization construction uses the adjoin Root nontrivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimitiveRootLocalization.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimitiveRootLocalization.lean#L35-L42

import Definitions.hex_8e.hex_89.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneLocPf
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Definitions.hex_1b.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_PrimitiveRootLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.PrimitiveRootLocalization
variable {A : Type} [CommRing A] (q : ℕ) [NeZero q] (hq : IsUnit (q : A))

theorem LateralTheory.E.PrimitiveRootLocalization.adjoinRoot_nontrivial [Nontrivial A] : Nontrivial (AdjoinRoot (cyclotomic q A)) := by sorry
