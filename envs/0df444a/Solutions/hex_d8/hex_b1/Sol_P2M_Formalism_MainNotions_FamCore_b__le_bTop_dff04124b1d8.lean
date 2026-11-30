-- Prove2me | solution 1 for P2M_Formalism_MainNotions_FamCore_b__le_bTop_dff04124b1d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:50.087049+00:00
-- url     : https://prove2.me/submissions/e2e4efab-6222-4a05-abd1-9b5a6d02ff23

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions
namespace FamCore
theorem _root_.solution {eps : ℝ} (Fm : FamCore eps) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) :
    (Fm.L x i).sc.b' ≤ Fm.bTop x := by
  have h := Fm.bTop_ge x hx i
  have hx0 : 0 < x := by linarith [Fm.one_lt_family_threshold]
  have hs0 : 0 < (Fm.L x i).sc.x := lt_trans zero_lt_one (Fm.L x i).sc.one_lt_alt
  have hb' : 0 ≤ (Fm.L x i).sc.b' := by
    unfold Formalism.BasicNotions.Scale.b' Formalism.BasicNotions.Scale.a Formalism.BasicNotions.Scale.b Formalism.BasicNotions.Scale.X'
    exact div_nonneg (mul_nonneg hs0.le (Real.exp_pos _).le) (Real.exp_pos _).le
  have hd : 0 ≤ (Fm.L x i).sc.delta1 := by
    unfold Formalism.BasicNotions.Scale.delta1
    exact Real.rpow_nonneg hs0.le _
  have hterm : 0 ≤ 2 * ((Fm.D x i).R.n : ℝ) * (Fm.L x i).sc.delta1 * x ^ (2 * eps) *
      (Fm.L x i).sc.b' / ((Fm.D x i).R.k : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hd)
      (Real.rpow_nonneg hx0.le _)) hb') (Nat.cast_nonneg _)
  linarith
end FamCore
end Formalism.MainNotions
