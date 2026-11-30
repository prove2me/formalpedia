-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.B.hboB_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:54.700125+00:00
-- url     : https://prove2.me/submissions/5bf5ac92-3f05-4c73-91c1-32779036157d

import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_31.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNumB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St Formalism.MainNotions.AuxBlock8.Pf.St.B
namespace Formalism.MainNotions.AuxBlock8.Pf.St.B
theorem _root_.solution (Y Pr1 G η c Nm kappaThresholdTwo Q DIf N k lb n' C31 lx DI v N1 Np : ℝ) (hY : 130 ≤ Y)
    (a1 : 0 ≤ Pr1) (b1 : Pr1 ≤ Y) (a2 : 0 ≤ G) (b2 : G ≤ Y) (a3 : 0 ≤ η) (b3 : η ≤ Y) (a4 : 0 ≤ c) (b4 : c ≤ Y)
    (a5 : 0 ≤ Nm) (b5 : Nm ≤ Y) (a6 : 0 ≤ kappaThresholdTwo) (b6 : kappaThresholdTwo ≤ Y) (a7 : 0 ≤ Q) (b7 : Q ≤ Y) (a8 : 0 ≤ DI) (b8 : DI ≤ Y)
    (a9 : 0 ≤ N) (b9 : N ≤ Y) (a10 : 0 ≤ k) (b10 : k ≤ Y) (a11 : 0 ≤ lb) (b11 : lb ≤ Y) (a12 : 0 ≤ n') (b12 : n' ≤ Y)
    (a13 : 0 ≤ C31) (b13 : C31 ≤ Y) (a14 : 0 ≤ lx) (b14 : lx ≤ Y) (a15 : 0 ≤ v) (b15 : v ≤ Y) (a16 : 0 ≤ N1)
    (b16 : N1 ≤ Y) (a17 : 0 ≤ Np) (b17 : Np ≤ Y) (a18 : 0 ≤ DIf)
    (hD : DIf ≤ DI * Np * v ^ 2 * (N1 ^ 5 + k ^ 3) * lb + 1) :
    Pr1 * G * (η + c + Nm) + kappaThresholdTwo * (Q * (8 * (DIf + 1) + kappaThresholdTwo * N * k * lb + 4 * N * c + 2 * n' * c) + k * Q +
      k * lb + c) + 2 * G * c + 40 * C31 * lx * (DI * v ^ 2 * (N1 ^ 5 + k ^ 3) * lb) + 3 ≤ Y ^ 13 := by
  have hY0 : 0 ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hD' : DIf ≤ Y * Y * Y ^ 2 * (Y ^ 5 + Y ^ 3) * Y + 1 := le_trans hD (by gcongr)
  have h1 : Pr1 * G * (η + c + Nm) + kappaThresholdTwo * (Q * (8 * (DIf + 1) + kappaThresholdTwo * N * k * lb + 4 * N * c + 2 * n' * c) + k * Q +
      k * lb + c) + 2 * G * c + 40 * C31 * lx * (DI * v ^ 2 * (N1 ^ 5 + k ^ 3) * lb) + 3 ≤
      Y * Y * (Y + Y + Y) + Y * (Y * (8 * ((Y * Y * Y ^ 2 * (Y ^ 5 + Y ^ 3) * Y + 1) + 1) + Y * Y * Y * Y + 4 * Y * Y +
        2 * Y * Y) + Y * Y + Y * Y + Y) + 2 * Y * Y + 40 * Y * Y * (Y * Y ^ 2 * (Y ^ 5 + Y ^ 3) * Y) + 3 := by gcongr
  have h2 : Y * Y * (Y + Y + Y) + Y * (Y * (8 * ((Y * Y * Y ^ 2 * (Y ^ 5 + Y ^ 3) * Y + 1) + 1) + Y * Y * Y * Y + 4 * Y * Y +
        2 * Y * Y) + Y * Y + Y * Y + Y) + 2 * Y * Y + 40 * Y * Y * (Y * Y ^ 2 * (Y ^ 5 + Y ^ 3) * Y) + 3 =
      8 * Y ^ 12 + 40 * Y ^ 11 + 8 * Y ^ 10 + 40 * Y ^ 9 + Y ^ 6 + 6 * Y ^ 4 + 5 * Y ^ 3 + 19 * Y ^ 2 + 3 := by ring
  have p : ∀ i : ℕ, i ≤ 12 → Y ^ i ≤ Y ^ 12 := fun i hi => pow_le_pow_right₀ hY1 hi
  have p11 := p 11 (by norm_num)
  have p10 := p 10 (by norm_num)
  have p9 := p 9 (by norm_num)
  have p6 := p 6 (by norm_num)
  have p4 := p 4 (by norm_num)
  have p3 := p 3 (by norm_num)
  have p2 := p 2 (by norm_num)
  have p0 : 1 ≤ Y ^ 12 := one_le_pow₀ hY1
  have p13 : 130 * Y ^ 12 ≤ Y ^ 13 := by
    calc 130 * Y ^ 12 ≤ Y * Y ^ 12 := mul_le_mul_of_nonneg_right hY (by positivity)
      _ = Y ^ 13 := by ring
  linarith
end Formalism.MainNotions.AuxBlock8.Pf.St.B
