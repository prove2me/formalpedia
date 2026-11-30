-- Prove2me | Theorems.hex_47.hex_7d.Thm_P2M_LateralTheory_E_LeafConsPfB_rpl_comp__ad74fd34f40f
-- name    : P2M_LateralTheory_E_LeafConsPfB_rpl_comp__ad74fd34f40f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:30:03.2139+00:00
-- url     : https://prove2.me/theorems/477d3a35-320c-55e8-b9f9-9015be5f682d
-- title:
--   P2 M Lateral Theory E Leaf Cons Pf B rpl comp  ad74fd34f40f: P2 M Lateral Theory E Leaf Cons Pf B rpl comp  ad74fd34f40f
-- statement:
--   The P2 M Lateral Theory E Leaf Cons Pf B rpl comp  ad74fd34f40f construction uses the P2 M Lateral Theory E Leaf Cons Pf B rpl comp  ad74fd34f40f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfB.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfB.lean#L27-L32

import Definitions.hex_25.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPf
import Definitions.hex_62.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfA
import Definitions.hex_57.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfB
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafConsPfB
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafConsPfA

theorem P2M_LateralTheory_E_LeafConsPfB_rpl_comp__ad74fd34f40f (q : ℕ) (i : ℤ) {U E U' E' U'' E'' : Scheme.{0}} (f : U ⟶ E) (f' : U' ⟶ E') (f'' : U'' ⟶ E'')
    (u : U' ⟶ U) (e : E' ⟶ E) (u' : U'' ⟶ U') (e' : E'' ⟶ E') (c : f' ≫ e = u ≫ f) (c' : f'' ≫ e' = u' ≫ f')
    (n : ℤ) (y) :
    rpl q i f' f'' u' e' c' n (rpl q i f f' u e c n y) =
      rpl q i f f'' (u' ≫ u) (e' ≫ e) (by rw [← Category.assoc, c', Category.assoc, c, Category.assoc]) n y := by sorry

alias «LateralTheory».«E».«LeafConsPfB».«rpl_comp'» := P2M_LateralTheory_E_LeafConsPfB_rpl_comp__ad74fd34f40f
