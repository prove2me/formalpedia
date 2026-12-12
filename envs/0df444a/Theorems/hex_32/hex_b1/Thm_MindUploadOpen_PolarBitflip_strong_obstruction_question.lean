-- Prove2me | Theorems.hex_32.hex_b1.Thm_MindUploadOpen_PolarBitflip_strong_obstruction_question
-- name    : MindUploadOpen.PolarBitflip.strong_obstruction_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:48:27.431408+00:00
-- url     : https://prove2.me/theorems/32b10e79-dce1-5ae2-86e8-03362e7a1004
-- title:
--   Open problem: does a shellable polar complex also exclude strong local obstructions?
-- statement:
--   The affirmative-side goal: for any neural code whose polar complex is shellable, after bitflipping the activity signs of any set of cells, the link of each missing face can be collapsed to the void complex by finitely many free-face removals.
-- source:
--   Vladimir Itskov, Alex Kunin, and Zvi Rosen, Hyperplane Neural Codes and the Polar Complex, arXiv:1801.02304v3 (4 February 2019), https://arxiv.org/html/1801.02304v3 ; published in Topological Data Analysis, Abel Symposia 15 (2020), pp.343-369, https://vitskov.github.io/homepage/papers/HyperplaneNeuralCodesandthePolarComplexpdf.pdf . Section 5 Discussion, open question on the gap between weak and strong bitflip local obstructions (published p.355). This is the affirmative branch of the authors open question, not an established theorem or a claimed affirmative conjecture. No hyperplane realization, representability, or stronger link condition is assumed.

import Definitions.hex_1d.hex_d3.Def_MOP_PolarBitflip

open MindUploadOpen.ConvexCodes
open MindUploadOpen.PolarBitflip

theorem MindUploadOpen.PolarBitflip.strong_obstruction_question
    (n : ℕ) (C : Code n) (hC : PolarShellable C) :
    NoStrongBitflip C := by
  sorry
