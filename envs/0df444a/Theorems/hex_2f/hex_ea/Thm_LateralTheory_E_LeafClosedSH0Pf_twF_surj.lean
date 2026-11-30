-- Prove2me | Theorems.hex_2f.hex_ea.Thm_LateralTheory_E_LeafClosedSH0Pf_twF_surj
-- name    : LateralTheory.E.LeafClosedSH0Pf.twF_surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:56:37.071564+00:00
-- url     : https://prove2.me/theorems/2fea295d-0c7f-5494-a67d-be604c4f50ce
-- title:
--   Leaf Closed SH0 Pf: tw F surj
-- statement:
--   The Leaf Closed SH0 Pf construction uses the tw F surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/A9OfA0A1EigenbasisA6.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/A9OfA0A1EigenbasisA6.lean#L22-L27

import Definitions.hex_29.hex_17.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBPf
import Definitions.hex_07.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_A9OfA0A1EigenbasisA6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedSH0Pf
open LateralTheory.E.E4 LateralTheory.E.LeafVanBPf

theorem LateralTheory.E.LeafClosedSH0Pf.twF_surj (hP : LeafPrimLift) (q : ℕ) (i : ℤ) {B C : CommRingCat.{0}} [HenselianLocalRing B] [Nontrivial C]
    (f : B ⟶ C) (hf : Function.Surjective f) : Function.Surjective ((twF q i).map f) := by sorry
