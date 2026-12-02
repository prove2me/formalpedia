-- Prove2me | Theorems.hex_21.hex_4a.Thm_LateralTheory_E_t_E3Cut_BC_of_one
-- name    : LateralTheory.E.t_E3Cut.BC.of_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:16.49615+00:00
-- url     : https://prove2.me/theorems/214ab5e8-a4be-529c-8f11-96659294f18e
-- title:
--   BC: of one
-- statement:
--   The BC construction uses the of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleBaseChangeFractionFieldIndEtaleOverPolynomi.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleBaseChangeFractionFieldIndEtaleOverPolynomi.lean#L66-L69

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_84.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEThree
import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E3Cut

theorem LateralTheory.E.t_E3Cut.BC.of_one {q : ℕ} {i : ℤ} {A Y C Y' : CommRingCat.{0}} {φ : A ⟶ Y} {c : A ⟶ C} {w : Y ⟶ Y'} {φ' : C ⟶ Y'}
    (h : IsPushout φ c w φ') (hr : RE q i φ') : BC q i φ c := by sorry
