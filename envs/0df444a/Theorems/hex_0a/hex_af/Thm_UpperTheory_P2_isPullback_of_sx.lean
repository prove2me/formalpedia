-- Prove2me | Theorems.hex_0a.hex_af.Thm_UpperTheory_P2_isPullback_of_sx
-- name    : UpperTheory.P2.isPullback_of_sx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:54.841122+00:00
-- url     : https://prove2.me/theorems/0aaf447c-db7f-53e8-ac99-ab97d3c0669b
-- title:
--   P2: is Pullback of sx
-- statement:
--   The P2 construction uses the is Pullback of sx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L180-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L180-L191

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2

theorem UpperTheory.P2.isPullback_of_sx {P A B C : Spc} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C} (w : a ≫ f = b ≫ g)
    (hinj : ∀ (p : ℕ) (T : Scheme.{0}) (x y : Sx P p T), x.map a = y.map a → x.map b = y.map b → x = y)
    (hex : ∀ (p : ℕ) (T : Scheme.{0}) (s : Sx A p T) (t : Sx B p T), s.map f = t.map g →
      ∃ x : Sx P p T, x.map a = s ∧ x.map b = t) : IsPullback a b f g := by sorry
