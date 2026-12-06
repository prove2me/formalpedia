-- Prove2me | Theorems.hex_24.hex_2e.Thm_P07EffectiveEightMinimumQuarticMultiplicationRankThirty
-- name    : P07EffectiveEightMinimumQuarticMultiplicationRankThirty
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T18:27:09.467841+00:00
-- url     : https://prove2.me/theorems/242e9a10-f976-51ca-ab17-21daf5d6326a
-- title:
--   The minimum multiplication rank for an effective eight-variable quartic is thirty
-- statement:
--   In the eight-variable square-zero algebra over $\mathbb F_2$, consider homogeneous squarefree quartics whose complementary four-form has contraction rank eight. The minimum rank of multiplication by such a quartic is exactly $30$. The result combines a universal lower bound with an attaining witness. It does not assert the complete rank spectrum or an Extended Frege lower bound.
-- source:
--   Lower bound https://prove2.me/theorems/4b3e25c5-3731-5a9a-98cd-21f94f90ce09; sharp pairing-rank witness https://prove2.me/theorems/b85b6e9b-c91f-59d5-9d96-041e78deaa8a; original research event https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl.

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
import Definitions.hex_53.hex_ba.Def_P07QuarticMultiplication

theorem P07EffectiveEightMinimumQuarticMultiplicationRankThirty :
    (∀ f : Finset (Fin 8) → ZMod 2,
      Module.finrank (ZMod 2)
        (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8 →
      30 ≤ (P07GlobalUpper.multiplication f).rank) ∧
    (∃ f : Finset (Fin 8) → ZMod 2,
      Module.finrank (ZMod 2)
        (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8 ∧
      (P07GlobalUpper.multiplication f).rank = 30) := by sorry
