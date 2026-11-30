-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.numerical_bound_first_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:51.166869+00:00
-- url     : https://prove2.me/submissions/54d2d97a-7f93-4807-b1c0-1ed9c8f45db1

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
theorem _root_.solution (Cs Cl m k n : ℝ) (hm8 : 8 ≤ m) (hmk : m ≤ k) (hs : 128 * |Cs| ≤ m) (hCl : 8 ≤ Cl)
    (hn0 : 0 ≤ n) : Cs * m ^ 3 ≤ Cl * k * m ^ 4 + n * m ^ 10 := by
  have hCs0 := abs_nonneg Cs
  have hCs : Cs ≤ |Cs| := le_abs_self _
  have hm4 : m ^ 4 ≤ Cl * k * m ^ 4 := by
    have : (1 : ℝ) ≤ Cl * k := by nlinarith
    exact le_mul_of_one_le_left (by positivity) this
  have hn0' : 0 ≤ n * m ^ 10 := by positivity
  have h1 : Cs * m ^ 3 ≤ m * m ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : m * m ^ 3 = m ^ 4 := by ring
  linarith
end Formalism.MainNotions.BridgeLemma
