-- Prove2me | solution 2 for ActuarialValuation.finiteHorizonBellmanValue_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:28.10549+00:00
-- url     : https://prove2.me/submissions/b5b1a7cc-63c5-433c-b003-0996ef8ccf68

import Mathlib
import Definitions.hex_c5.hex_b4.Def_actuarial_finiteHorizonBellmanValue
open MeasureTheory
open ActuarialValuation
theorem solution {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (reward : S → A → ℝ)
  (v : ℝ) (terminal : S → ℝ) (s : S)
  :
  finiteHorizonBellmanValue P reward v terminal 0 s = terminal s := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold finiteHorizonBellmanValue; try unfold reward; try unfold terminal; first | rfl | simp_all | ring | omega | grind | aesop)
