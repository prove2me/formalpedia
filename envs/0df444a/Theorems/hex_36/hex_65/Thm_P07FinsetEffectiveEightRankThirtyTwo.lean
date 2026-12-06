-- Prove2me | Theorems.hex_36.hex_65.Thm_P07FinsetEffectiveEightRankThirtyTwo
-- name    : P07FinsetEffectiveEightRankThirtyTwo
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T19:17:10.526347+00:00
-- url     : https://prove2.me/theorems/366521d0-ad96-55e2-a314-9cafd0331809
-- title:
--   An effective eight-variable quartic of multiplication rank 32 in the finite-set model
-- statement:
--   There exists a homogeneous squarefree quartic in the eight-variable square-zero algebra over $\mathbb F_2$ whose complementary four-form has contraction rank $8$ and whose multiplication map has rank $32$. This states attainability in the same finite-set model used for the general rank bound and formula.
-- source:
--   Explicit effective-eight rank-32 witness, P07 research event P07:v3:20261205T101030Z:01: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl; multiplication-rank formula https://prove2.me/theorems/eb1488b8-df1c-5f3f-8445-df250a1ba54c

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
import Definitions.hex_53.hex_ba.Def_P07QuarticMultiplication

theorem P07FinsetEffectiveEightRankThirtyTwo : ∃ f : Finset (Fin 8) → ZMod 2,
    Module.finrank (ZMod 2)
      (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8 ∧
    (P07GlobalUpper.multiplication f).rank = 32 := by sorry
