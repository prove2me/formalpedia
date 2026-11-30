-- Prove2me | solution 1 for Formalism.CL.CSharpG.level_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:26:20.082614+00:00
-- url     : https://prove2.me/submissions/651162bf-b5b7-45f6-8367-2dbe2c555296

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_53.hex_01.Thm_Formalism_CL_CSharpG_p_pos
import Theorems.hex_45.hex_71.Thm_Formalism_CL_CSharpG_one_lt_p
import Theorems.hex_51.hex_7b.Thm_Formalism_CL_CSharpG_rp_pos
import Theorems.hex_70.hex_d7.Thm_Formalism_CL_CSharpG_bd_one
import Theorems.hex_01.hex_64.Thm_Formalism_CL_CSharpG_dg_one
import Theorems.hex_35.hex_6e.Thm_Formalism_CL_CSharpG_dg_mono
import Theorems.hex_ab.hex_e8.Thm_Formalism_CL_CSharpG_dg_add
import Theorems.hex_70.hex_2c.Thm_Formalism_CL_CSharpG_km1
import Theorems.hex_d6.hex_56.Thm_Formalism_CL_CSharpG_uu_succ
import Theorems.hex_0d.hex_4f.Thm_Formalism_CL_CSharpG_hfacts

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
theorem _root_.solution {g : ℕ} (L : Level p g) : Level p (g + 1) := by
  have H := hfacts L
  have hQ : (0 : ℝ) < (p : ℝ) ^ g := pow_pos p_pos g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    rw [uu_succ, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact bd_one (by positivity) b
    · by_cases hb : p ^ (g + 1) < b
      · rw [H.dg b hb, norm_zero]; exact (rp_pos _).le
      · refine (H.bd b).trans (Real.rpow_le_rpow_of_exponent_le one_lt_p.le ?_)
        have hb' : (b : ℝ) ≤ (p : ℝ) ^ (g + 1) := by exact_mod_cast (not_lt.mp hb)
        rw [km1, pow_succ] at *
        have hP : (1 : ℝ) < p := one_lt_p
        set t := (b : ℝ) / ((p : ℝ) ^ g * p) with ht
        have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; exact hb'
        have e1 : 1 / (p : ℝ) ^ g * b = p * t := by rw [ht]; field_simp
        have e2 : 1 / ((p : ℝ) ^ g * p) * b = t := by rw [ht]; field_simp
        rw [e1, e2]
        nlinarith
  · rw [uu_succ]
    exact dg_add (dg_mono (Nat.zero_le _) dg_one) H.dg
  · rw [uu_succ, map_add, coeff_one, if_neg (pow_pos hp.out.pos _).ne', zero_add, H.top]
  · right; rw [uu_succ, map_add, coeff_one, if_pos rfl, H.c0, add_zero]
end Formalism.CL.CSharpG
