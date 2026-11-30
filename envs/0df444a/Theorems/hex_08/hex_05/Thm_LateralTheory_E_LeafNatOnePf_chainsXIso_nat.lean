-- Prove2me | Theorems.hex_08.hex_05.Thm_LateralTheory_E_LeafNatOnePf_chainsXIso_nat
-- name    : LateralTheory.E.LeafNatOnePf.chainsXIso_nat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:36:03.979679+00:00
-- url     : https://prove2.me/theorems/080511a1-ee0e-5536-97c2-35c4c51451cd
-- title:
--   Leaf Nat One Pf: chains XIso nat
-- statement:
--   The Leaf Nat One Pf construction uses the chains XIso nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatOnePf.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatOnePf.lean#L19-L26

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_65.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_LeafNatOnePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafNatOnePf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafNatOnePf.chainsXIso_nat {E E' : Spc} (f : E ⟶ E') (p : ℕ) :
    (chainsXIso R E p).inv ≫ ((chains R).map f).f (-(p : ℤ)) =
      (free R).map (f.app (op (SimplexCategory.mk p))) ≫ (chainsXIso R E' p).inv := by sorry
