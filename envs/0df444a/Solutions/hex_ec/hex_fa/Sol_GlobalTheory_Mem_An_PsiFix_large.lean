-- Prove2me | solution 1 for GlobalTheory.Mem.An.PsiFix.large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:23:13.163856+00:00
-- url     : https://prove2.me/submissions/a6776fff-9164-431b-bcb1-1759830bd403

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_e4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZerosInWindowFiniteAndPosOrder
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIndicatorLeZsumR
import Definitions.hex_a5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0TruncatedExplicitFormula
import Definitions.hex_72.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0ZeroFreeRegionBound
import Theorems.hex_7f.hex_b1.Thm_GlobalTheory_Mem_An_PsiFix_exists_re_le
import Theorems.hex_7a.hex_45.Thm_GlobalTheory_Mem_An_PsiFix_zsumR_recip_split
import Theorems.hex_4c.hex_1b.Thm_GlobalTheory_Mem_An_PsiFix_norm_zsum_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c5.hex_32.Thm_GlobalTheory_Mem_An_ExplUsed_explicit_formula_used
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_Mem_An_ZeroWindow_finite_and_one_le_zmult
import Theorems.hex_c3.hex_e7.Thm_GlobalTheory_Mem_An_zsumR_eq_sum_toFinset
import Theorems.hex_ed.hex_fd.Thm_GlobalTheory_Mem_An_zsumR_recip_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.PsiFix
namespace GlobalTheory.Mem.An.PsiFix
theorem _root_.solution (h1 : ExplZeta) (h2 : ExplChi) (h3 : LogDerOne) (h4 : ZeroCount) (hZ : Formalism.ZeroFreeDirichlet.ZFRDirichlet)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ s : ℝ, 1 ≤ s → Real.log (3 * q) ≤ s →
      ‖GlobalTheoryTheory.psi0 χ (Real.exp (s ^ 2))‖ ≤ K * s ^ 4 * (Real.exp (s ^ 2) * Real.exp (-c * s)) := by
  obtain ⟨c, hc, hc1, hre⟩ := exists_re_le hZ q χ
  obtain ⟨C1, hC1⟩ := GlobalTheory.Mem.An.ExplUsed.explicit_formula_used h1 h2 h3
  obtain ⟨C2, hC2⟩ := zsumR_recip_le h4
  set A := zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) with hA
  have hA0 : 0 ≤ A := by
    rw [hA, zsumR_eq_sum_toFinset χ 0 1 _ (ZeroWindow.finite_and_one_le_zmult q χ 0 1).1]
    positivity
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  refine ⟨|C1| * (9 + 2 + A) + (A + 4 * |C2|), c, by positivity, hc, fun s hs hs' => ?_⟩
  have hs0 : 0 < s := by linarith
  have hss : s ≤ s ^ 2 := by nlinarith
  have hT2 : 2 ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hTu : Real.exp s ≤ Real.exp (s ^ 2) := Real.exp_le_exp.2 hss
  have hlq : Real.log q ≤ s := (Real.log_le_log (by linarith) (by linarith)).trans hs'
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq
  have e1 := hC1 q χ hχ _ _ hT2 hTu
  have e2 := (hC2 q χ hχ _ hT2).1
  set u := Real.exp (s ^ 2) with hu
  have hu0 : 0 < u := Real.exp_pos _
  set E := u * Real.exp (-c * s) with hE
  have l1 : Real.log (q * u) = Real.log q + s ^ 2 := by
    rw [Real.log_mul (by positivity) hu0.ne', hu, Real.log_exp]
  have l2 : Real.log (q * u * Real.exp s) = Real.log q + s ^ 2 + s := by
    rw [Real.log_mul (by positivity) (by positivity), l1, Real.log_exp]
  have l3 : Real.log (q * Real.exp s) = Real.log q + s := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  rw [l1, l2, ← hA] at e1
  rw [l3] at e2
  have hE1 : u / Real.exp s ≤ E := by
    rw [hE, div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hu0.le
  have hE2 : 1 ≤ E := le_trans (by rw [le_div_iff₀ (Real.exp_pos _)]; linarith) hE1
  have hB : ∀ ρ ∈ zerosIn χ 0 (Real.exp s), ‖(u : ℂ) ^ ρ‖ ≤ E := by
    intro ρ hρ
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, hE, hu, ← Real.exp_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    calc s ^ 2 * ρ.re ≤ s ^ 2 * (1 - c / s) := mul_le_mul_of_nonneg_left (hre s hs hs' ρ hρ) (by positivity)
      _ = _ := by field_simp; ring
  have e3 := norm_zsum_le χ _ u E hB
  have e4 := zsumR_recip_split χ (Real.exp s)
  rw [← hA] at e4
  have hs4 : 1 ≤ s ^ 4 := one_le_pow₀ hs
  have hs24 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have e5 : zsumR χ 0 (Real.exp s) (fun ρ => 1 / ‖ρ‖) ≤ (A + 4 * |C2|) * s ^ 4 := by
    have a1 : C2 * (Real.log q + s) ^ 2 ≤ |C2| * (4 * s ^ 4) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _))
    have a2 : A ≤ A * s ^ 4 := le_mul_of_one_le_right hA0 hs4
    linarith
  have e6 : u * (Real.log q + s ^ 2 + s) ^ 2 / Real.exp s + (Real.log q + s ^ 2) + A ≤
      (9 + 2 + A) * s ^ 4 * E := by
    have a1 : (Real.log q + s ^ 2 + s) ^ 2 ≤ 9 * s ^ 4 := by
      calc (Real.log q + s ^ 2 + s) ^ 2 ≤ (3 * s ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = _ := by ring
    have a2 : u * (Real.log q + s ^ 2 + s) ^ 2 / Real.exp s ≤ 9 * s ^ 4 * E := by
      calc u * (Real.log q + s ^ 2 + s) ^ 2 / Real.exp s
          = (Real.log q + s ^ 2 + s) ^ 2 * (u / Real.exp s) := by ring
        _ ≤ _ := mul_le_mul a1 hE1 (by positivity) (by positivity)
    have a3 : (2 + A) * s ^ 4 ≤ (2 + A) * s ^ 4 * E := le_mul_of_one_le_right (by positivity) hE2
    have a4 : A ≤ A * s ^ 4 := le_mul_of_one_le_right hA0 hs4
    linarith
  have e7 : C1 * (u * (Real.log q + s ^ 2 + s) ^ 2 / Real.exp s + (Real.log q + s ^ 2) + A) ≤
      |C1| * ((9 + 2 + A) * s ^ 4 * E) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left e6 (abs_nonneg _))
  have e8 : E * zsumR χ 0 (Real.exp s) (fun ρ => 1 / ‖ρ‖) ≤ E * ((A + 4 * |C2|) * s ^ 4) :=
    mul_le_mul_of_nonneg_left e5 (by linarith)
  have e9 := norm_sub_le (GlobalTheoryTheory.psi0 χ u + zsum χ 0 (Real.exp s) (fun ρ => (u : ℂ) ^ ρ / ρ))
    (zsum χ 0 (Real.exp s) (fun ρ => (u : ℂ) ^ ρ / ρ))
  rw [add_sub_cancel_right] at e9
  linarith
end GlobalTheory.Mem.An.PsiFix
