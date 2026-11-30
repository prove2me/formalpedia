-- Prove2me | Theorems.hex_1d.hex_04.Thm_LateralTheory_E_GenPf_Rel_res
-- name    : LateralTheory.E.GenPf.Rel.res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:29:27.306697+00:00
-- url     : https://prove2.me/theorems/1d0462f9-49e6-55b2-8fdd-f72a3b7a710c
-- title:
--   Rel: res
-- statement:
--   The Rel construction uses the res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L220-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L220-L225

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf

theorem LateralTheory.E.GenPf.Rel.res {q : ℕ} {j k l : ℤ} {X Y : Scheme.{0}} {y : Sec (tw q k) X} {x : Sec (tw q j) X} {z : Sec (tw q l) X}
    (hr : Rel y x z) (f : Y ⟶ X) : Rel (Sec.res f y) (Sec.res f x) (Sec.res f z) := by sorry
