-- Prove2me | Theorems.hex_1d.hex_25.Thm_LateralTheory_E_E4_pl_comp
-- name    : LateralTheory.E.E4.pl_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:20:22.494918+00:00
-- url     : https://prove2.me/theorems/1d259e91-53b9-4304-9985-9e1b58ef32fc
-- title:
--   E4: pl comp
-- statement:
--   The E4 construction uses the pl comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0TwistOverClosedField.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0TwistOverClosedField.lean#L110-L112

import Definitions.hex_bd.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEFour
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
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
open LateralTheory LateralTheory.E LateralTheory.E.E4

theorem LateralTheory.E.E4.pl_comp (q : ℕ) (i : ℤ) {Z Y X : Scheme.{0}} (g : Z ⟶ Y) (f : Y ⟶ X) (m : ℤ) (x : Ht q (sch.obj X) m i) :
    pl q i (g ≫ f) m x = pl q i g m (pl q i f m x) := by sorry
