-- Prove2me | solution 1 for Formalism.CL.CSharpG.E_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:02:27.051674+00:00
-- url     : https://prove2.me/submissions/eecf733e-c72f-4700-9213-39e66995660e

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_d2.hex_65.Thm_Formalism_CL_CSharpG_dg_mul
import Theorems.hex_36.hex_d5.Thm_Formalism_CL_CSharpG_dg_pow
import Theorems.hex_35.hex_6e.Thm_Formalism_CL_CSharpG_dg_mono
import Theorems.hex_ab.hex_e8.Thm_Formalism_CL_CSharpG_dg_add
import Theorems.hex_0d.hex_4f.Thm_Formalism_CL_CSharpG_hfacts
import Theorems.hex_33.hex_1d.Thm_Formalism_CL_CSharpG_level
import Theorems.hex_58.hex_be.Thm_Formalism_CL_CSharpG_TT_dg
import Theorems.hex_ca.hex_4f.Thm_Formalism_CL_CSharpG_LL_dg
import Theorems.hex_24.hex_d1.Thm_Formalism_CL_CSharpG_ineq1
import Theorems.hex_27.hex_8d.Thm_Formalism_CL_CSharpG_ineq2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution (g : ℕ) : ∀ n : ℕ, 1 ≤ n →
    Dg p (p ^ (g + 1) * n - 1) (hh p g ^ n - TT p g ^ n) := by
  have H := hfacts (level (p := p) g)
  have hN0 : 0 < p ^ (g + 1) := pow_pos hp.out.pos _
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, pow_one, mul_one]; exact LL_dg g
  | succ n hn ih =>
    have e : hh p g ^ (n + 1) - TT p g ^ (n + 1) =
        hh p g * (hh p g ^ n - TT p g ^ n) + (hh p g - TT p g) * TT p g ^ n := by ring
    rw [e, Nat.mul_succ]
    apply dg_add
    · exact dg_mono (ineq1 _ _ (Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hN0 hn).ne'))
        (dg_mul H.dg ih)
    · have := dg_mul (LL_dg g) (dg_pow (TT_dg (p := p) g) n)
      rw [mul_comm n] at this
      exact dg_mono (ineq2 _ _ hN0) this
end Formalism.CL.CSharpG
