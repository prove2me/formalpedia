-- Prove2me | Theorems.hex_42.hex_12.Thm_Sqrt6KissingBound_kissingConfiguration_root_le_sqrt6
-- name    : Sqrt6KissingBound.kissingConfiguration_root_le_sqrt6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T06:11:04.579991+00:00
-- url     : https://prove2.me/theorems/42125cbb-354c-55e0-b2e1-3d05e6f9c692
-- title:
--   Sqrt6 Kissing Bound: kissing Configuration root le sqrt6
-- statement:
--   Taking the positive dimensional root preserves the universal bound.
--
--   Source: https://github.com/sebastienpalcoux/sqrt6-kissing-bound/blob/cc87870ad897f0fe15e3cdffd3d7acd15f0c1ba9/Sqrt6KissingBound/Optimality.lean#L132-L140
-- source:
--   https://github.com/sebastienpalcoux/sqrt6-kissing-bound/blob/cc87870ad897f0fe15e3cdffd3d7acd15f0c1ba9/Sqrt6KissingBound/Optimality.lean#L132-L140

import Definitions.hex_90.hex_01.Def_Sqrt6KissingBound_KissingBound
import Definitions.hex_bd.hex_cc.Def_Sqrt6KissingBound_StandardGeometry
import Definitions.hex_93.hex_1f.Def_Sqrt6KissingBound_Optimality
set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section

theorem Sqrt6KissingBound.kissingConfiguration_root_le_sqrt6 {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (EuclideanSpace ℝ (Fin n)))
    (hX : IsKissingConfiguration X) :
    (X.card : ℝ) ^ ((n : ℝ)⁻¹) ≤ Real.sqrt 6 := by sorry
