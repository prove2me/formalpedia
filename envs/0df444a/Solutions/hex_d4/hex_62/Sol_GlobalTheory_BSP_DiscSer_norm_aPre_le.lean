-- Prove2me | solution 1 for GlobalTheory.BSP.DiscSer.norm_aPre_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:02:37.136364+00:00
-- url     : https://prove2.me/submissions/683aa7a3-5dd9-458c-9353-1e9c5f73f031

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormCoeffWittDisc
import Theorems.hex_c4.hex_ee.Thm_GlobalTheory_BSP_DiscSer_phi_alg
import Theorems.hex_2f.hex_4d.Thm_GlobalTheory_BSP_DiscSer_aPre_apply
import Theorems.hex_05.hex_03.Thm_GlobalTheory_BSP_DiscSer_aPre_mono
import Theorems.hex_ca.hex_c9.Thm_GlobalTheory_BSP_DiscSer_norm_W_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscSer
variable (l : ℕ) {W : Type} [CommRing W] (ρ : ℝ≥0)
namespace GlobalTheory.BSP.DiscSer
theorem _root_.solution (hl : 0 < l) (hρ : ρ ≤ 1) (y : PreDisc l (X : W⟦X⟧) ρ) (n : ℕ) :
    ‖aPre l ρ n y‖ * (ρ : ℝ) ^ n ≤ ‖y‖ := by
  suffices h : ∀ r : ℝ, 0 < r → y ∈ ball l (X : W⟦X⟧) ρ r → ∀ n, ‖aPre l ρ n y‖ * (ρ : ℝ) ^ n ≤ r from
    le_of_forall_gt_imp_ge_of_dense fun r hr =>
      h r ((norm_nonneg y).trans_lt hr) (mem_ball_of_gauge_lt l _ ρ hr) n
  have hρ' : (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ
  have hl' : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hadd : ∀ (r : ℝ) (n : ℕ) (z w : PreDisc l (0 : W) 1), ‖z‖ * (ρ : ℝ) ^ n ≤ r → ‖w‖ * (ρ : ℝ) ^ n ≤ r →
      ‖z + w‖ * (ρ : ℝ) ^ n ≤ r := fun r n z w hz hw =>
    (mul_le_mul_of_nonneg_right (gauge_add_le_max l (0 : W) 1 z w) (by positivity)).trans
      (by rw [max_mul_of_nonneg _ _ (by positivity)]; exact max_le hz hw)
  intro r hr hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, c, h1, rfl⟩ := hx
    intro n
    rw [aPre_mono]
    split_ifs with hn
    · subst hn
      calc _ ≤ (l : ℝ) ^ c / (l : ℝ) ^ a * (ρ : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (norm_W_mono l hl a c) (by positivity)
        _ ≤ r := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; exact h1
    · rw [norm_zero, zero_mul]; exact hr.le
  | zero => intro n; rw [map_zero, norm_zero, zero_mul]; exact hr.le
  | add x y _ _ hx hy => intro n; rw [map_add]; exact hadd r n _ _ (hx n) (hy n)
  | smul s x _ hx =>
    intro n
    rw [aPre_apply, Algebra.smul_def, map_mul, phi_alg, coeff_mul]
    refine Finset.sum_induction _ (fun z => ‖z‖ * (ρ : ℝ) ^ n ≤ r) (fun z w hz hw => hadd r n z w hz hw)
      (by rw [norm_zero, zero_mul]; exact hr.le) (fun p hp => ?_)
    have hp2 : p.2 ≤ n := by have := _root_.Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega
    rw [coeff_map]
    calc ‖algebraMap W (PreDisc l (0 : W) 1) (coeff p.1 s) * coeff p.2 (phi l ρ x)‖ * (ρ : ℝ) ^ n
        ≤ (1 * ‖coeff p.2 (phi l ρ x)‖) * (ρ : ℝ) ^ p.2 :=
          mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (norm_algebraMap_le (l := l) (u := (0 : W)) (ρ := 1) _) (norm_nonneg _)))
            (pow_le_pow_of_le_one (by positivity) hρ' hp2) (by positivity) (by positivity)
      _ ≤ r := by rw [one_mul]; exact hx p.2
end GlobalTheory.BSP.DiscSer
