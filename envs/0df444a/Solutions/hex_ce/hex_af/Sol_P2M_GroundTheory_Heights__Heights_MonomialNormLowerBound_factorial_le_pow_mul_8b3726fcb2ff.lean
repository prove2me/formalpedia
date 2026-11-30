-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_factorial_le_pow_mul_8b3726fcb2ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:44:57.193202+00:00
-- url     : https://prove2.me/submissions/65e03c29-3243-4c6a-8f5a-4da007ca2727

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_06.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PMonomialNormLowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Finset
namespace GroundTheory.Heights₂.Heights
namespace MonomialNormLowerBound
theorem _root_.solution (i n : ℕ) (hi : 1 ≤ i) :
    (n + i - 1).factorial ≤ (n + i) ^ i * n.factorial * (i - 1).factorial := by
  have hk : n ≤ n + i - 1 := by omega
  have hsub : n + i - 1 - n = i - 1 := by omega
  have hspec := Nat.choose_mul_factorial_mul_factorial hk
  rw [hsub] at hspec
  have hch : (n + i - 1).choose n ≤ (n + i) ^ i := by
    rw [← Nat.choose_symm hk, hsub]
    calc (n + i - 1).choose (i - 1) ≤ (n + i - 1) ^ (i - 1) := Nat.choose_le_pow _ _
      _ ≤ (n + i) ^ (i - 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n + i) ^ i := Nat.pow_le_pow_right (by omega) (by omega)
  calc (n + i - 1).factorial = (n + i - 1).choose n * n.factorial * (i - 1).factorial := hspec.symm
    _ ≤ (n + i) ^ i * n.factorial * (i - 1).factorial := by gcongr
end MonomialNormLowerBound
end GroundTheory.Heights₂.Heights
