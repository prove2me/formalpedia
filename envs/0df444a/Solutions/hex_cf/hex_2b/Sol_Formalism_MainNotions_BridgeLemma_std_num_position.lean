-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.std_num_position
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:40:59.563065+00:00
-- url     : https://prove2.me/submissions/dc8e2969-b69e-4d2f-ae1f-983fff762c44

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (Cs m k r De : ℝ) (hm8 : 8 ≤ m) (hk8 : 8 * m ^ 2 ≤ k) (hs : 128 * |Cs| ≤ m)
    (hr : 2 * r + 2 = m) (hDel : k ^ 2 ≤ De) :
    2 * (Cs * (r + 1) ^ 2) + 1 ≤ 3 * De ∧ 4 ≤ De ∧ Cs * (r + 1) ^ 2 ≤ De - 4 := by
  have hCs0 := abs_nonneg Cs
  have hCs : Cs ≤ |Cs| := le_abs_self _
  have hD64 : 64 * m ^ 4 ≤ De := by
    refine le_trans ?_ hDel
    have : (8 * m ^ 2) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hk8 2
    have e : (8 * m ^ 2) ^ 2 = 64 * m ^ 4 := by ring
    linarith
  have hm4' : (4096 : ℝ) ≤ m ^ 4 := by
    calc (4096 : ℝ) = 8 ^ 4 := by norm_num
      _ ≤ m ^ 4 := pow_le_pow_left₀ (by norm_num) hm8 4
  have hCr : Cs * (r + 1) ^ 2 ≤ m ^ 4 := by
    have e : r + 1 = m / 2 := by linarith
    rw [e]
    have h1 : Cs * (m / 2) ^ 2 ≤ m * (m / 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : m * (m / 2) ^ 2 = m ^ 3 / 4 := by ring
    have h3 : m ^ 3 ≤ m ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : 0 ≤ m ^ 3 := by positivity
    linarith
  exact ⟨by linarith, by linarith, by linarith⟩
end Formalism.MainNotions.BridgeLemma
