-- Prove2me | Theorems.hex_2c.hex_27.Thm_LateralTheory_E_PrimitiveRootLocalization_cycPair_hasMap_root
-- name    : LateralTheory.E.PrimitiveRootLocalization.cycPair_hasMap_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:37.622043+00:00
-- url     : https://prove2.me/theorems/2c275f28-3e5e-5907-a7c2-34221a45e939
-- title:
--   Primitive Root Localization: cyc Pair has Map root
-- statement:
--   The Primitive Root Localization construction uses the cyc Pair has Map root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimitiveRootLocalization.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PrimitiveRootLocalization.lean#L30-L33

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

theorem LateralTheory.E.PrimitiveRootLocalization.cycPair_hasMap_root : (cycPair q hq).HasMap (AdjoinRoot.root (cyclotomic q A)) := by sorry
