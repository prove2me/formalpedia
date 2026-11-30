-- Prove2me | solution 1 for CompressedSensingRadar.bp_noise_stability
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:41:01.546488+00:00
-- url     : https://prove2.me/submissions/446c47fa-966c-48fd-8ab3-30cb349c3809

import Mathlib
import Definitions.hex_ee.hex_c9.Def_CompressedSensingRadar_Basic

open MeasureTheory ProbabilityTheory

namespace CompressedSensingRadar

theorem _root_.solution (N : ℕ) (Φ : Matrix (Fin N) (Fin (N ^ 2)) ℂ) (hΦ : HasUnitAtoms Φ)
    (K : ℕ) (s : Fin (N ^ 2) → ℂ) (hs : IsSparse K s) (ε T : ℝ) (hT : 0 < T)
    (hK : (K : ℝ) < (1 + coherence Φ) / (2 * coherence Φ + 4 * ε * Real.sqrt N / T))
    (e : Fin N → ℂ) (he : ∀ n, ‖e n‖ ≤ ε) (sstar : Fin (N ^ 2) → ℂ)
    (hstar : IsNoisyBPSolution Φ (Φ.mulVec s + e) ε sstar) :
    norm1 (s - sstar) ≤ T := by
  classical
  set h : Fin (N ^ 2) → ℂ := s - sstar
  set S : Finset (Fin (N ^ 2)) := {i | s i ≠ 0}.toFinset
  have hS_card : S.card ≤ K := by
    have hs' := hs
    unfold IsSparse suppCard at hs'
    rwa [Set.ncard_eq_toFinset_card'] at hs'
  have h_feas : ∀ n, ‖(Φ.mulVec s - (Φ.mulVec s + e)) n‖ ≤ ε := fun n => by
    have hsub : (Φ.mulVec s - (Φ.mulVec s + e)) n = -e n := by
      simp [Pi.sub_apply, Pi.add_apply]
    rw [hsub, norm_neg]
    exact he n
  have h_norm1_le : norm1 sstar ≤ norm1 s := hstar.2 s h_feas
  have h_s_compl : ∑ i ∈ Sᶜ, ‖s i‖ = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : s i = 0 := by
      simpa [S] using Finset.mem_compl.mp hi
    simp [hi']
  have h_s_sum : norm1 s = ∑ i ∈ S, ‖s i‖ := by
    unfold norm1
    rw [← Finset.sum_add_sum_compl S (fun i => ‖s i‖), h_s_compl, add_zero]
  have h_sstar_sum : norm1 sstar = ∑ i ∈ S, ‖sstar i‖ + ∑ i ∈ Sᶜ, ‖sstar i‖ := by
    unfold norm1
    exact (Finset.sum_add_sum_compl S (fun i => ‖sstar i‖)).symm
  have h_h_compl : ∑ i ∈ Sᶜ, ‖h i‖ = ∑ i ∈ Sᶜ, ‖sstar i‖ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : s i = 0 := by
      simpa [S] using Finset.mem_compl.mp hi
    have hh : h i = -sstar i := by
      simp [h, Pi.sub_apply, hi']
    rw [hh, norm_neg]
  have h_S_tri : ∑ i ∈ S, ‖s i‖ ≤ ∑ i ∈ S, ‖sstar i‖ + ∑ i ∈ S, ‖h i‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h_eq : s i = sstar i + h i := by
      simp [h, Pi.sub_apply]
    simpa [← h_eq] using norm_add_le (sstar i) (h i)
  have h_cone : norm1 h ≤ 2 * ∑ i ∈ S, ‖h i‖ := by
    have h_h_sum : norm1 h = ∑ i ∈ S, ‖h i‖ + ∑ i ∈ Sᶜ, ‖h i‖ := by
      unfold norm1
      exact (Finset.sum_add_sum_compl S (fun i => ‖h i‖)).symm
    linarith
  by_cases hN : N = 0
  · subst hN
    have h0 : norm1 h = 0 := by
      unfold norm1
      exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
    linarith
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
  by_cases hK0 : K = 0
  · have hS_empty : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hK0 ▸ hS_card))
    have hsum0 : ∑ i ∈ S, ‖h i‖ = 0 := by rw [hS_empty, Finset.sum_empty]
    linarith
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
  have hε_nonneg : 0 ≤ ε := le_trans (norm_nonneg _) (he ⟨0, hN_pos⟩)
  have hμ_nonneg : 0 ≤ coherence Φ := by
    unfold coherence
    refine Real.iSup_nonneg fun i => Real.iSup_nonneg fun i' => Real.iSup_nonneg fun _ => ?_
    exact norm_nonneg _
  have hb3 : ∀ i i' : Fin (N ^ 2), BddAbove (Set.range fun (_ : i ≠ i') => ‖ip (atom Φ i) (atom Φ i')‖) :=
    fun i i' => ⟨‖ip (atom Φ i) (atom Φ i')‖, by rintro _ ⟨_, rfl⟩; rfl⟩
  have hb2 : ∀ i : Fin (N ^ 2), BddAbove (Set.range fun i' => ⨆ (_ : i ≠ i'), ‖ip (atom Φ i) (atom Φ i')‖) :=
    fun _ => (Set.finite_range _).bddAbove
  have hb1 : BddAbove (Set.range fun i : Fin (N ^ 2) => ⨆ i', ⨆ (_ : i ≠ i'), ‖ip (atom Φ i) (atom Φ i')‖) :=
    (Set.finite_range _).bddAbove
  have hμ_le : ∀ i i' : Fin (N ^ 2), i ≠ i' → ‖ip (atom Φ i) (atom Φ i')‖ ≤ coherence Φ := by
    intro i i' hne
    unfold coherence
    refine le_ciSup_of_le hb1 i ?_
    refine le_ciSup_of_le (hb2 i) i' ?_
    exact le_ciSup (hb3 i i') hne
  have h_res_pt : ∀ n : Fin N, ‖(Φ.mulVec h) n‖ ≤ 2 * ε := fun n => by
    have h_eq : (Φ.mulVec h) n = -((Φ.mulVec sstar - (Φ.mulVec s + e)) n) - e n := by
      simp only [h, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply]
      ring
    calc ‖(Φ.mulVec h) n‖
      _ = ‖-((Φ.mulVec sstar - (Φ.mulVec s + e)) n) - e n‖ := by rw [h_eq]
      _ ≤ ‖-((Φ.mulVec sstar - (Φ.mulVec s + e)) n)‖ + ‖e n‖ := norm_sub_le _ _
      _ = ‖(Φ.mulVec sstar - (Φ.mulVec s + e)) n‖ + ‖e n‖ := by rw [norm_neg]
      _ ≤ ε + ε := add_le_add (hstar.1 n) (he n)
      _ = 2 * ε := by ring
  have h_res_norm2 : norm2 (Φ.mulVec h) ≤ 2 * ε * Real.sqrt N := by
    unfold norm2
    have h_sum_sq : ∑ n : Fin N, ‖(Φ.mulVec h) n‖ ^ 2 ≤ (2 * ε * Real.sqrt N) ^ 2 := by
      calc ∑ n : Fin N, ‖(Φ.mulVec h) n‖ ^ 2
        _ ≤ ∑ _n : Fin N, (2 * ε) ^ 2 := by
            refine Finset.sum_le_sum fun n _ => ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (h_res_pt n) 2
        _ = (N : ℝ) * (2 * ε) ^ 2 := by simp
        _ = (2 * ε * Real.sqrt N) ^ 2 := by
            rw [mul_pow (2 * ε) (Real.sqrt N), Real.sq_sqrt (Nat.cast_nonneg N)]
            ring
    calc Real.sqrt (∑ n : Fin N, ‖(Φ.mulVec h) n‖ ^ 2)
      _ ≤ Real.sqrt ((2 * ε * Real.sqrt N) ^ 2) := Real.sqrt_le_sqrt h_sum_sq
      _ = 2 * ε * Real.sqrt N := Real.sqrt_sq (by positivity)
  have hCS : ∀ u v : Fin N → ℂ, ‖ip u v‖ ≤ norm2 u * norm2 v := fun u v => by
    unfold ip norm2
    calc ‖∑ n, star (u n) * v n‖
      _ ≤ ∑ n, ‖star (u n) * v n‖ := norm_sum_le _ _
      _ = ∑ n, ‖u n‖ * ‖v n‖ := by simp [norm_mul, norm_star]
      _ ≤ Real.sqrt (∑ n, ‖u n‖ ^ 2) * Real.sqrt (∑ n, ‖v n‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun n => ‖u n‖) (fun n => ‖v n‖)
  have hip_self : ∀ i : Fin (N ^ 2), ip (atom Φ i) (atom Φ i) = 1 := fun i => by
    have h1 : Real.sqrt (∑ n, ‖atom Φ i n‖ ^ 2) = 1 := hΦ i
    have h2 : ∑ n, ‖atom Φ i n‖ ^ 2 = 1 := by
      have hnonneg : 0 ≤ ∑ n, ‖atom Φ i n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [Real.sq_sqrt hnonneg]
    unfold ip
    have h3 : ∀ n, star (atom Φ i n) * atom Φ i n = ((‖atom Φ i n‖ ^ 2 : ℝ) : ℂ) := fun n => by
      rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    simp_rw [h3]
    rw [← Complex.ofReal_one, ← h2]
    push_cast
    rfl
  have hip_mulVec : ∀ i : Fin (N ^ 2),
      ip (atom Φ i) (Φ.mulVec h) = ∑ j : Fin (N ^ 2), h j * ip (atom Φ i) (atom Φ j) := fun i => by
    unfold ip atom Matrix.mulVec dotProduct
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have h_coeff_bound : ∀ i : Fin (N ^ 2),
      (1 + coherence Φ) * ‖h i‖ ≤ 2 * ε * Real.sqrt N + coherence Φ * norm1 h := fun i => by
    have h_split : ip (atom Φ i) (Φ.mulVec h) =
        h i + ∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j) := by
      rw [hip_mulVec i, ← Finset.add_sum_erase Finset.univ
        (fun j => h j * ip (atom Φ i) (atom Φ j)) (Finset.mem_univ i), hip_self i, mul_one]
    have h_hi_eq : h i = ip (atom Φ i) (Φ.mulVec h) -
        ∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j) := by rw [h_split, add_sub_cancel_right]
    have h_erase_bound : ‖∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j)‖ ≤
        coherence Φ * (norm1 h - ‖h i‖) := by
      have h_sum_erase : ‖h i‖ + ∑ j ∈ Finset.univ.erase i, ‖h j‖ = norm1 h :=
        Finset.add_sum_erase Finset.univ (fun j => ‖h j‖) (Finset.mem_univ i)
      calc ‖∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j)‖
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖h j * ip (atom Φ i) (atom Φ j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖h j‖ * coherence Φ := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (hμ_le i j (Ne.symm (Finset.ne_of_mem_erase hj))) (norm_nonneg _)
        _ = (∑ j ∈ Finset.univ.erase i, ‖h j‖) * coherence Φ := (Finset.sum_mul _ _ _).symm
        _ = coherence Φ * (norm1 h - ‖h i‖) := by rw [← h_sum_erase]; ring
    have h_ip_bound : ‖ip (atom Φ i) (Φ.mulVec h)‖ ≤ 2 * ε * Real.sqrt N := by
      calc ‖ip (atom Φ i) (Φ.mulVec h)‖
        _ ≤ norm2 (atom Φ i) * norm2 (Φ.mulVec h) := hCS _ _
        _ = 1 * norm2 (Φ.mulVec h) := by rw [hΦ i]
        _ ≤ 1 * (2 * ε * Real.sqrt N) := mul_le_mul_of_nonneg_left h_res_norm2 zero_le_one
        _ = 2 * ε * Real.sqrt N := one_mul _
    have h_tri : ‖h i‖ ≤ ‖ip (atom Φ i) (Φ.mulVec h)‖ +
        ‖∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j)‖ := by
      rw [h_hi_eq]
      exact norm_sub_le _ _
    linarith
  have h_norm1_nonneg : 0 ≤ norm1 h := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h_sum_S_bound : (1 + coherence Φ) * ∑ i ∈ S, ‖h i‖ ≤
      (K : ℝ) * (2 * ε * Real.sqrt N + coherence Φ * norm1 h) := by
    have hS_le : (S.card : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hS_card
    calc (1 + coherence Φ) * ∑ i ∈ S, ‖h i‖
      _ = ∑ i ∈ S, (1 + coherence Φ) * ‖h i‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ S, (2 * ε * Real.sqrt N + coherence Φ * norm1 h) :=
          Finset.sum_le_sum fun i _ => h_coeff_bound i
      _ = (S.card : ℝ) * (2 * ε * Real.sqrt N + coherence Φ * norm1 h) := by simp [mul_add]
      _ ≤ (K : ℝ) * (2 * ε * Real.sqrt N + coherence Φ * norm1 h) :=
          mul_le_mul_of_nonneg_right hS_le (by positivity)
  have h_main_ineq : (1 + coherence Φ - 2 * (K : ℝ) * coherence Φ) * norm1 h ≤
      4 * (K : ℝ) * ε * Real.sqrt N := by
    have h1 : (1 + coherence Φ) * norm1 h ≤ 2 * ((1 + coherence Φ) * ∑ i ∈ S, ‖h i‖) :=
      calc (1 + coherence Φ) * norm1 h
        _ ≤ (1 + coherence Φ) * (2 * ∑ i ∈ S, ‖h i‖) :=
            mul_le_mul_of_nonneg_left h_cone (by linarith)
        _ = 2 * ((1 + coherence Φ) * ∑ i ∈ S, ‖h i‖) := by ring
    linarith
  have hD_nonneg : 0 ≤ 2 * coherence Φ + 4 * ε * Real.sqrt N / T := by positivity
  have hD_pos : 0 < 2 * coherence Φ + 4 * ε * Real.sqrt N / T := by
    rcases eq_or_lt_of_le hD_nonneg with hD_zero | hD_pos
    · exfalso
      rw [← hD_zero, div_zero] at hK
      have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      linarith
    · exact hD_pos
  have hK_mul : (K : ℝ) * (2 * coherence Φ + 4 * ε * Real.sqrt N / T) < 1 + coherence Φ :=
    (lt_div_iff₀ hD_pos).mp hK
  have hK_div : (4 * (K : ℝ) * ε * Real.sqrt N) / T <
      1 + coherence Φ - 2 * (K : ℝ) * coherence Φ := by
    have h_eq : (K : ℝ) * (2 * coherence Φ + 4 * ε * Real.sqrt N / T) =
        2 * (K : ℝ) * coherence Φ + (4 * (K : ℝ) * ε * Real.sqrt N) / T := by ring
    linarith
  have hK_T : 4 * (K : ℝ) * ε * Real.sqrt N <
      (1 + coherence Φ - 2 * (K : ℝ) * coherence Φ) * T := (div_lt_iff₀ hT).mp hK_div
  have h_rhs_nonneg : 0 ≤ 4 * (K : ℝ) * ε * Real.sqrt N := by positivity
  have h_coeff_pos : 0 < 1 + coherence Φ - 2 * (K : ℝ) * coherence Φ := by
    nlinarith
  nlinarith

end CompressedSensingRadar
