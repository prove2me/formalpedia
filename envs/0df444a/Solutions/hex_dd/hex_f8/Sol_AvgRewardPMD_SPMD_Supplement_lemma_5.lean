-- Prove2me | solution 1 for AvgRewardPMD.SPMD.Supplement.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:15.434031+00:00
-- url     : https://prove2.me/submissions/0c1ef4ee-39ab-4145-a872-4f759e7276e5

import Mathlib
import Definitions.hex_72.hex_e1.Def_AvgRewardPMD_SPMD_Setting
import Definitions.hex_f8.hex_48.Def_AvgRewardPMD_SPMD_Supplement_Actor

open AvgRewardPMD
open AvgRewardPMD.SPMD
open AvgRewardPMD.SPMD.Supplement

open FoundationsML.ReinforcementLearning

theorem solution {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (hmix : IsMixing P) (herg : IsErgodic P)
    (c : S → A → ℝ) (h : S → (A → ℝ) → ℝ) (ω : ℝ) (hω : 0 < ω)
    (hconv : IsKLStrongConvex h ω) (Γ : ℝ) (hΓ : IsGammaBound P Γ)
    {Ω : Type*} (Qhat : ℕ → Ω → S × A → ℝ) (π : ℕ → Ω → S → A → ℝ) (lam : ℕ → ℝ)
    (hiter : IsSPMDIterates h lam Qhat π) (k : ℕ) (hlam : ∀ j ≤ k, 0 < lam j) (ξ : Ω) (s s₀ : S) :
    (avgCost P (π (k + 1) ξ) (fun s a => c s a + h s (π (k + 1) ξ s)) s₀
        - avgCost P (π k ξ) (fun s a => c s a + h s (π k ξ s)) s₀) / (1 - Γ)
      ≤ ∑ a, Qhat k ξ (s, a) * (π (k + 1) ξ s a - π k ξ s a)
          + h s (π (k + 1) ξ s) - h s (π k ξ s)
          + kl (π (k + 1) ξ s) (π k ξ s) / lam k
          + lam k * span (fun x => Qhat k ξ x
              - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 / (8 * (1 - Γ)) := by
                classical
                obtain ⟨hΓ0, hΓ1, hΓν⟩ := hΓ
                obtain ⟨hπ0, hstep⟩ := hiter ξ
                obtain ⟨tmix, hmixing⟩ := hmix
                have hAne : Nonempty A := by
                  by_contra hne
                  rw [not_nonempty_iff] at hne
                  have := (hstep 0 s).1.2
                  simp at this
                have hcard : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
                have hpol : ∀ j, IsPolicy (π j ξ) := by
                  intro j
                  cases j with
                  | zero =>
                    intro s
                    refine ⟨fun a => ?_, ?_⟩
                    · rw [hπ0]; positivity
                    · simp only [hπ0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                      field_simp
                  | succ j => intro s; exact (hstep j s).1
                -- stochasticity
                have hMnn : ∀ σ : S → A → ℝ, IsPolicy σ → ∀ u v, 0 ≤ stateMatrix P σ u v := by
                  intro σ hσ u v
                  simp only [stateMatrix, Matrix.of_apply, InducedTransition]
                  exact Finset.sum_nonneg fun a _ => mul_nonneg ((hσ u).1 a) ((hP u a).1 v)
                have hMrow : ∀ σ : S → A → ℝ, IsPolicy σ → ∀ u, ∑ v, stateMatrix P σ u v = 1 := by
                  intro σ hσ u
                  simp only [stateMatrix, Matrix.of_apply, InducedTransition]
                  rw [Finset.sum_comm]
                  simp_rw [← Finset.mul_sum, (hP u _).2, mul_one]
                  exact (hσ u).2
                -- geometric decay
                have hdecay : ∀ σ : S → A → ℝ, IsPolicy σ → ∀ ν : S → ℝ,
                    MarkovMixing.IsStationary (stateMatrix P σ) ν →
                    (∃ t : ℕ, 1 ≤ t ∧ ∀ q ∈ stdSimplex ℝ S,
                      ∑ s', |∑ s, q s * ((stateMatrix P σ) ^ t) s s' - ν s'| ≤ 1 / 2) →
                    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ c < 1 ∧ ∀ (f : S → ℝ) (s : S) (n : ℕ),
                      |(Matrix.mulVec (stateMatrix P σ ^ n) f) s - ∑ s', ν s' * f s'| ≤ C * (∑ s', |f s'|) * c ^ n := by
                  rintro σ hσ ν hν ⟨t, ht1, htq⟩
                  set M := stateMatrix P σ with hM
                  have hν1 : ∑ s, ν s = 1 := hν.1.2
                  have hMrow' : ∀ u, ∑ v, M u v = 1 := hMrow σ hσ
                  have hνM1 : ∀ v, ∑ u, ν u * M u v = ν v := by
                    intro v
                    have := congrFun hν.2 v
                    simpa [Matrix.vecMul, dotProduct] using this
                  have hνM : ∀ n : ℕ, ∀ v, ∑ u, ν u * (M ^ n) u v = ν v := by
                    intro n
                    induction n with
                    | zero => intro v; simp [Matrix.one_apply]
                    | succ n ih =>
                      intro v
                      rw [pow_succ]
                      simp only [Matrix.mul_apply, Finset.mul_sum]
                      rw [Finset.sum_comm]
                      simp_rw [← mul_assoc, ← Finset.sum_mul, ih]
                      exact hνM1 v
                  have hrow : ∀ n : ℕ, ∀ u, ∑ v, (M ^ n) u v = 1 := by
                    intro n
                    induction n with
                    | zero => intro u; simp [Matrix.one_apply]
                    | succ n ih =>
                      intro u
                      rw [pow_succ]
                      simp only [Matrix.mul_apply]
                      rw [Finset.sum_comm]
                      simp_rw [← Finset.mul_sum, hMrow', mul_one]
                      exact ih u
                  have hstep1 : ∀ d : S → ℝ, ∑ v, |∑ u, d u * M u v| ≤ ∑ u, |d u| := by
                    intro d
                    calc ∑ v, |∑ u, d u * M u v| ≤ ∑ v, ∑ u, |d u| * M u v := by
                          apply Finset.sum_le_sum; intro v _
                          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                          congr 1; ext u; rw [abs_mul, abs_of_nonneg (hMnn σ hσ u v)]
                      _ = ∑ u, |d u| := by
                          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hMrow', mul_one]
                  have hstept : ∀ d : S → ℝ, ∑ u, d u = 0 →
                      ∑ v, |∑ u, d u * (M ^ t) u v| ≤ (1 / 2) * ∑ u, |d u| := by
                    intro d hd
                    have hu : ∀ u, ∑ v, |(M ^ t) u v - ν v| ≤ 1 / 2 := by
                      intro u
                      have := htq (Pi.single u 1) (single_mem_stdSimplex ℝ u)
                      simpa [Pi.single_apply] using this
                    calc ∑ v, |∑ u, d u * (M ^ t) u v| = ∑ v, |∑ u, d u * ((M ^ t) u v - ν v)| := by
                          congr 1; ext v; congr 1
                          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd, zero_mul, sub_zero]
                      _ ≤ ∑ v, ∑ u, |d u| * |(M ^ t) u v - ν v| := by
                          apply Finset.sum_le_sum; intro v _
                          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                          congr 1; ext u; rw [abs_mul]
                      _ = ∑ u, |d u| * ∑ v, |(M ^ t) u v - ν v| := by
                          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
                      _ ≤ ∑ u, |d u| * (1 / 2) := by
                          apply Finset.sum_le_sum; intro u _
                          exact mul_le_mul_of_nonneg_left (hu u) (abs_nonneg _)
                      _ = (1 / 2) * ∑ u, |d u| := by rw [← Finset.sum_mul, mul_comm]
                  have hgen : ∀ s : S, ∀ n : ℕ, ∑ v, |(M ^ n) s v - ν v| ≤ 4 * ((1/2 : ℝ) ^ (1 / (t:ℝ))) ^ n := by
                    intro s
                    set r : ℕ → S → ℝ := fun n v => (M ^ n) s v - ν v with hr
                    set D : ℕ → ℝ := fun n => ∑ v, |r n v| with hD
                    have hrs : ∀ n, ∑ v, r n v = 0 := by
                      intro n; simp only [hr, Finset.sum_sub_distrib, hrow, hν1]; ring
                    have hr1 : ∀ n v, r (n + 1) v = ∑ u, r n u * M u v := by
                      intro n v
                      simp only [hr, pow_succ, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, hνM1]
                    have hrt : ∀ n v, r (n + t) v = ∑ u, r n u * (M ^ t) u v := by
                      intro n v
                      simp only [hr, pow_add, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, hνM]
                    have hD1 : ∀ n, D (n + 1) ≤ D n := by
                      intro n; simp only [hD]; simp_rw [hr1 n]; exact hstep1 _
                    have hDt : ∀ n, D (n + t) ≤ D n / 2 := by
                      intro n; simp only [hD]; simp_rw [hrt n]
                      have := hstept (r n) (hrs n); linarith
                    have hD0 : D 0 ≤ 2 := by
                      simp only [hD, hr, pow_zero]
                      calc ∑ v, |(1 : Matrix S S ℝ) s v - ν v| ≤ ∑ v, (|(1 : Matrix S S ℝ) s v| + |ν v|) :=
                            Finset.sum_le_sum fun v _ => abs_sub _ _
                        _ = 2 := by
                            rw [Finset.sum_add_distrib]
                            simp only [Matrix.one_apply]
                            have : ∑ v, |ν v| = 1 := by
                              rw [← hν1]; exact Finset.sum_congr rfl fun v _ => abs_of_nonneg (hν.1.1 v)
                            rw [this]
                            have h1 : ∑ v, |(if s = v then (1:ℝ) else 0)| = 1 := by
                              simp [apply_ite]
                            rw [h1]; norm_num
                    have hanti : Antitone D := antitone_nat_of_succ_le hD1
                    set cc : ℝ := (1/2 : ℝ) ^ (1 / (t:ℝ)) with hcc
                    have hcc0 : 0 ≤ cc := Real.rpow_nonneg (by norm_num) _
                    have htpos : (0:ℝ) < t := by exact_mod_cast ht1
                    have hcct : cc ^ t = 1 / 2 := by
                      rw [hcc, ← Real.rpow_mul_natCast (by norm_num), one_div_mul_cancel htpos.ne', Real.rpow_one]
                    have hcc1 : cc ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
                    intro n
                    induction n using Nat.strong_induction_on with
                    | _ n ih =>
                      by_cases hn : n < t
                      · have h1 : cc ^ t ≤ cc ^ n := pow_le_pow_of_le_one hcc0 hcc1 hn.le
                        have h2 := hanti (Nat.zero_le n)
                        show D n ≤ 4 * cc ^ n
                        linarith
                      · push Not at hn
                        obtain ⟨m, rfl⟩ : ∃ m, n = m + t := ⟨n - t, by omega⟩
                        have h1 := ih m (by omega)
                        have h2 := hDt m
                        show D (m + t) ≤ 4 * cc ^ (m + t)
                        rw [pow_add, hcct]
                        change D m ≤ 4 * cc ^ m at h1
                        linarith
                  refine ⟨4, (1/2 : ℝ) ^ (1 / (t:ℝ)), by norm_num, Real.rpow_nonneg (by norm_num) _,
                    Real.rpow_lt_one (by norm_num) (by norm_num) (by
                      have : (0:ℝ) < t := by exact_mod_cast ht1
                      positivity), ?_⟩
                  intro f s n
                  have hrw : (Matrix.mulVec (M ^ n) f) s - ∑ s', ν s' * f s'
                      = ∑ v, ((M ^ n) s v - ν v) * f v := by
                    simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
                  rw [hrw]
                  calc |∑ v, ((M ^ n) s v - ν v) * f v| ≤ ∑ v, |(M ^ n) s v - ν v| * ∑ s', |f s'| := by
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
                        rw [abs_mul]
                        exact mul_le_mul_of_nonneg_left
                          (Finset.single_le_sum (f := fun s' => |f s'|) (fun _ _ => abs_nonneg _)
                            (Finset.mem_univ v)) (abs_nonneg _)
                    _ = (∑ v, |(M ^ n) s v - ν v|) * ∑ s', |f s'| := by rw [Finset.sum_mul]
                    _ ≤ (4 * ((1/2 : ℝ) ^ (1 / (t:ℝ))) ^ n) * ∑ s', |f s'| :=
                        mul_le_mul_of_nonneg_right (hgen s n) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                    _ = 4 * (∑ s', |f s'|) * ((1/2 : ℝ) ^ (1 / (t:ℝ))) ^ n := by ring
                have havg : ∀ σ : S → A → ℝ, IsPolicy σ → ∀ ν : S → ℝ,
                    MarkovMixing.IsStationary (stateMatrix P σ) ν →
                    (∃ t : ℕ, 1 ≤ t ∧ ∀ q ∈ stdSimplex ℝ S,
                      ∑ s', |∑ s, q s * ((stateMatrix P σ) ^ t) s s' - ν s'| ≤ 1 / 2) →
                    ∀ (c' : S → A → ℝ) (s : S), avgCost P σ c' s = ∑ s', ν s' * InducedReward σ c' s' := by
                  intro σ hσ ν hν hmx c' s
                  obtain ⟨C, cc, hC, hc0', hc1', hb⟩ := hdecay σ hσ ν hν hmx
                  have hT : Filter.Tendsto (fun n : ℕ => (Matrix.mulVec (stateMatrix P σ ^ n) (InducedReward σ c')) s)
                      Filter.atTop (nhds (∑ s', ν s' * InducedReward σ c' s')) := by
                    rw [tendsto_iff_norm_sub_tendsto_zero]
                    refine squeeze_zero (g := fun n => C * (∑ s', |InducedReward σ c' s'|) * cc ^ n)
                      (fun n => norm_nonneg _) (fun n => ?_) ?_
                    · rw [Real.norm_eq_abs]; exact hb _ s n
                    · have := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0' hc1').const_mul
                        (C * ∑ s', |InducedReward σ c' s'|)
                      simpa using this
                  unfold avgCost
                  exact hT.cesaro.limUnder_eq
                have hpinsker : ∀ p q : A → ℝ, p ∈ stdSimplex ℝ A → q ∈ stdSimplex ℝ A → (∀ a, 0 < q a) →
                    (∑ a, |p a - q a|) ^ 2 ≤ 2 * kl p q := by
                  have hscalar : ∀ t : ℝ, 0 ≤ t → 0 ≤ 2 * (t + 2) * (t * Real.log t - t + 1) - 3 * (t - 1) ^ 2 := by
                    set ψ : ℝ → ℝ := fun t => (t + 1) * Real.log t - 2 * (t - 1) with hψ
                    set φ : ℝ → ℝ := fun t => 2 * (t + 2) * (t * Real.log t - t + 1) - 3 * (t - 1) ^ 2 with hφ
                    have hdψ : ∀ t : ℝ, 0 < t → HasDerivAt ψ (Real.log t + 1 / t - 1) t := by
                      intro t ht
                      have h1 : HasDerivAt (fun t => Real.log t) t⁻¹ t := Real.hasDerivAt_log ht.ne'
                      have := (((hasDerivAt_id t).add_const 1).mul h1).sub (((hasDerivAt_id t).sub_const 1).const_mul 2)
                      have key : HasDerivAt ψ (1 * Real.log t + (id t + 1) * t⁻¹ - 2 * 1) t := this
                      convert key using 1
                      simp only [id]; field_simp; ring
                    have hψmono : MonotoneOn ψ (Set.Ioi 0) := by
                      apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
                      · intro t ht; exact (hdψ t ht).continuousAt.continuousWithinAt
                      · intro t ht; rw [interior_Ioi] at ht; exact (hdψ t ht).differentiableAt.differentiableWithinAt
                      · intro t ht
                        rw [interior_Ioi] at ht
                        rw [(hdψ t ht).deriv]
                        have := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
                        rw [Real.log_inv] at this
                        rw [one_div]; linarith
                    have hψ1 : ψ 1 = 0 := by simp [hψ]
                    have hdφ : ∀ t : ℝ, 0 < t → HasDerivAt φ (4 * ψ t) t := by
                      intro t ht
                      have h1 : HasDerivAt (fun t => Real.log t) t⁻¹ t := Real.hasDerivAt_log ht.ne'
                      have := ((((hasDerivAt_id t).add_const 2).const_mul 2).mul
                        ((((hasDerivAt_id t).mul h1).sub (hasDerivAt_id t)).add_const 1)).sub
                        ((((hasDerivAt_id t).sub_const 1).pow 2).const_mul 3)
                      have key : HasDerivAt φ (2 * 1 * ((t * Real.log t - t) + 1) + 2 * (t + 2) * (1 * Real.log t + t * t⁻¹ - 1) -
                        3 * ((2:ℕ) * (t - 1) ^ (2 - 1) * 1)) t := this
                      convert key using 1
                      simp only [hψ]; field_simp; ring
                    have hφc : ContinuousOn φ (Set.Ici 0) := by
                      have : Continuous φ := by
                        simp only [hφ]
                        have := Real.continuous_mul_log
                        fun_prop
                      exact this.continuousOn
                    have hφ1 : φ 1 = 0 := by simp [hφ]
                    have hmono : MonotoneOn φ (Set.Ici 1) := by
                      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
                      · exact hφc.mono (Set.Ici_subset_Ici.mpr zero_le_one)
                      · intro t ht; rw [interior_Ici] at ht
                        exact (hdφ t (lt_trans zero_lt_one ht)).differentiableAt.differentiableWithinAt
                      · intro t ht
                        rw [interior_Ici] at ht
                        have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht
                        rw [(hdφ t ht0).deriv]
                        have := hψmono (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) ht0 ht.le
                        linarith
                    have hanti : AntitoneOn φ (Set.Icc 0 1) := by
                      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
                      · exact hφc.mono Set.Icc_subset_Ici_self
                      · intro t ht; rw [interior_Icc] at ht
                        exact (hdφ t ht.1).differentiableAt.differentiableWithinAt
                      · intro t ht
                        rw [interior_Icc] at ht
                        rw [(hdφ t ht.1).deriv]
                        have := hψmono ht.1 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) ht.2.le
                        linarith
                    intro t ht
                    show 0 ≤ φ t
                    rcases le_total t 1 with h | h
                    · have := hanti ⟨ht, h⟩ ⟨zero_le_one, le_rfl⟩ h
                      linarith
                    · have := hmono (Set.mem_Ici.mpr le_rfl) h h
                      linarith
                  intro p q hp hq hqpos
                  have hpt : ∀ a, 3 * (p a - q a) ^ 2 / (2 * (p a + 2 * q a))
                      ≤ p a * Real.log (p a / q a) - p a + q a := by
                    intro a
                    have hqa := hqpos a
                    have hpa := hp.1 a
                    have h := hscalar (p a / q a) (div_nonneg hpa hqa.le)
                    have hw : 0 < p a + 2 * q a := by linarith
                    rw [div_le_iff₀ (by positivity)]
                    set L := Real.log (p a / q a)
                    set t := p a / q a with ht
                    have hp' : p a = q a * t := by rw [ht]; field_simp
                    rw [hp']
                    have e2 : (q a * t * L - q a * t + q a) * (2 * (q a * t + 2 * q a)) - 3 * (q a * t - q a) ^ 2
                        = q a ^ 2 * (2 * (t + 2) * (t * L - t + 1) - 3 * (t - 1) ^ 2) := by ring
                    have : 0 ≤ q a ^ 2 * (2 * (t + 2) * (t * L - t + 1) - 3 * (t - 1) ^ 2) :=
                      mul_nonneg (sq_nonneg _) h
                    linarith
                  have hkl : kl p q = ∑ a, (p a * Real.log (p a / q a) - p a + q a) := by
                    unfold kl; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2]; ring
                  have hT := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun a => |p a - q a|)
                    (g := fun a => p a + 2 * q a) (fun a _ => by linarith [hp.1 a, hqpos a])
                  have hg3 : ∑ a, (p a + 2 * q a) = 3 := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]; norm_num
                  rw [hg3] at hT
                  simp only [sq_abs] at hT
                  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
                  rw [← hkl] at hsum
                  have : ∑ a, 3 * (p a - q a) ^ 2 / (2 * (p a + 2 * q a))
                      = 3 / 2 * ∑ a, (p a - q a) ^ 2 / (p a + 2 * q a) := by
                    rw [Finset.mul_sum]; congr 1; ext a; rw [← div_div]; ring
                  linarith
                have hpos : ∀ j ≤ k, ∀ s a, 0 < π j ξ s a := by
                  have hlogdiv : ∀ x : ℝ, 0 ≤ x → ∀ q : ℝ, 0 < q →
                      x * Real.log (x / q) = x * Real.log x - x * Real.log q := by
                    intro x hx q hq
                    rcases hx.eq_or_lt with h0 | h0
                    · subst h0; simp
                    · rw [Real.log_div h0.ne' hq.ne']; ring
                  intro j
                  induction j with
                  | zero => intro _ s a; rw [hπ0]; positivity
                  | succ j ih =>
                    intro hj s a₀
                    have hl : 0 < lam j := hlam j (by omega)
                    have hq := ih (by omega) s
                    have hp : π (j + 1) ξ s ∈ stdSimplex ℝ A := (hstep j s).1
                    have hqs : π j ξ s ∈ stdSimplex ℝ A := hpol j s
                    have hopt := (hstep j s).2
                    set p := π (j + 1) ξ s with hpdef
                    set q := π j ξ s with hqdef
                    rcases (hp.1 a₀).eq_or_lt with h0 | h0
                    swap
                    · exact h0
                    exfalso
                    obtain ⟨Fp, hFp⟩ : ∃ x : ℝ, x = lam j * (∑ a, Qhat j ξ (s, a) * p a + h s p) + kl p q :=
                      ⟨_, rfl⟩
                    obtain ⟨K, hK⟩ : ∃ x : ℝ, x = lam j * (∑ a, Qhat j ξ (s, a) * q a + h s q) := ⟨_, rfl⟩
                    have hqa := hq a₀
                    set ε := Real.exp (-(|Fp| + |K| + 1) / q a₀) with hε
                    have hε0 : 0 < ε := Real.exp_pos _
                    have hε1 : ε ≤ 1 := by
                      rw [hε, Real.exp_le_one_iff]
                      apply div_nonpos_of_nonpos_of_nonneg _ hqa.le
                      linarith [abs_nonneg Fp, abs_nonneg K]
                    have hlogε : q a₀ * Real.log ε = -(|Fp| + |K| + 1) := by
                      rw [hε, Real.log_exp]; field_simp
                    set y : A → ℝ := fun a => (1 - ε) * p a + ε * q a with hy
                    have hyn : ∀ a, 0 ≤ y a := fun a =>
                      add_nonneg (mul_nonneg (by linarith) (hp.1 a)) (mul_nonneg hε0.le (hqs.1 a))
                    have hys : y ∈ stdSimplex ℝ A := by
                      refine ⟨hyn, ?_⟩
                      simp only [hy, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hqs.2]; ring
                    have hconvh := (hconv s).2.1.2 hp hqs (by linarith : (0:ℝ) ≤ 1 - ε) hε0.le
                      (by ring : (1 - ε) + ε = 1)
                    have hyeq : (1 - ε) • p + ε • q = y := by ext a; simp [hy]
                    rw [hyeq] at hconvh
                    simp only [smul_eq_mul] at hconvh
                    have hlin : ∑ a, Qhat j ξ (s, a) * y a
                        = (1 - ε) * ∑ a, Qhat j ξ (s, a) * p a + ε * ∑ a, Qhat j ξ (s, a) * q a := by
                      simp only [hy, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                      congr 1 <;> (congr 1; ext a; ring)
                    have hkly : kl y q ≤ (1 - ε) * kl p q + ε * Real.log ε * q a₀ := by
                      unfold kl
                      have hterm : ∀ a, y a * Real.log (y a / q a) ≤ (1 - ε) * (p a * Real.log (p a / q a))
                          + (if a = a₀ then ε * Real.log ε * q a₀ else 0) := by
                        intro a
                        have hpa := hp.1 a
                        have hqa' := hq a
                        by_cases ha : a = a₀
                        · subst ha
                          have hya : y a = ε * q a := by simp only [hy, ← h0]; ring
                          rw [if_pos rfl, hya, ← h0, mul_div_assoc, div_self hqa'.ne', mul_one]
                          simp
                          ring_nf
                          exact le_rfl
                        · rw [if_neg ha, add_zero, hlogdiv _ (hyn a) _ hqa', hlogdiv _ hpa _ hqa']
                          have hc := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hpa) (Set.mem_Ici.mpr hqa'.le)
                            (by linarith : (0:ℝ) ≤ 1 - ε) hε0.le (by ring : (1 - ε) + ε = 1)
                          simp only [smul_eq_mul] at hc
                          simp only [hy]
                          linear_combination hc
                      calc ∑ a, y a * Real.log (y a / q a)
                          ≤ ∑ a, ((1 - ε) * (p a * Real.log (p a / q a))
                              + (if a = a₀ then ε * Real.log ε * q a₀ else 0)) :=
                            Finset.sum_le_sum fun a _ => hterm a
                        _ = (1 - ε) * ∑ a, p a * Real.log (p a / q a) + ε * Real.log ε * q a₀ := by
                            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
                            simp
                    have hopty := hopt y hys
                    have h1 : lam j * h s y ≤ lam j * ((1 - ε) * h s p + ε * h s q) :=
                      mul_le_mul_of_nonneg_left hconvh hl.le
                    have hmain : ε * (lam j * (∑ a, Qhat j ξ (s, a) * p a + h s p) + kl p q)
                        ≤ ε * (lam j * (∑ a, Qhat j ξ (s, a) * q a + h s q)) + ε * (q a₀ * Real.log ε) := by
                      linear_combination hopty + h1 + hkly + lam j * hlin
                    rw [← hFp, ← hK, ← mul_add] at hmain
                    have := le_of_mul_le_mul_left hmain hε0
                    rw [hlogε] at this
                    linarith [le_abs_self Fp, neg_abs_le K, neg_abs_le Fp, le_abs_self K]
                set σ := π k ξ with hσdef
                set σ' := π (k + 1) ξ with hσ'def
                set c0 : S → A → ℝ := fun s a => c s a + h s (σ s) with hc0
                set c1 : S → A → ℝ := fun s a => c s a + h s (σ' s) with hc1
                obtain ⟨ν, hν, t, ht1, -, htq⟩ := hmixing σ (hpol k)
                obtain ⟨ν', hν', t', ht1', -, htq'⟩ := hmixing σ' (hpol (k + 1))
                set ρ := ∑ s', ν s' * InducedReward σ c0 s' with hρ
                have hρs : ∀ s, avgCost P σ c0 s = ρ := havg σ (hpol k) ν hν ⟨t, ht1, htq⟩ c0
                have hρ' : avgCost P σ' c1 s₀ = ∑ s', ν' s' * InducedReward σ' c1 s' :=
                  havg σ' (hpol (k + 1)) ν' hν' ⟨t', ht1', htq'⟩ c1 s₀
                have hPoisson : ∃ V : S → ℝ, (∀ x : S × A, diffQ P σ c0 x =
                    c0 x.1 x.2 - ρ + ∑ s', P x.1 x.2 s' * V s') ∧
                    (∀ s, ∑ a, σ s a * diffQ P σ c0 (s, a) = V s) := by
                  obtain ⟨C, cc, hC, hcc0, hcc1, hb⟩ := hdecay σ (hpol k) ν hν ⟨t, ht1, htq⟩
                  set M := stateMatrix P σ with hM
                  have hMrow' : ∀ u, ∑ v, M u v = 1 := hMrow σ (hpol k)
                  set r := InducedReward σ c0 with hr
                  set v : ℕ → S → ℝ := fun n u => (Matrix.mulVec (M ^ n) r) u - ρ with hv
                  set B := C * ∑ s', |r s'| with hB
                  have hvb : ∀ n u, |v n u| ≤ B * cc ^ n := fun n u => hb r u n
                  have hgeo : Summable (fun n : ℕ => B * cc ^ n) :=
                    (summable_geometric_of_lt_one hcc0 hcc1).mul_left B
                  have hvsum : ∀ u, Summable (fun n => v n u) := fun u =>
                    Summable.of_norm_bounded hgeo (fun n => by rw [Real.norm_eq_abs]; exact hvb n u)
                  set V : S → ℝ := fun u => ∑' n, v n u with hV
                  set G : ℕ → S × A → ℝ := fun n x =>
                    (Matrix.mulVec (saTransition P σ ^ n) (fun y => c0 y.1 y.2)) x with hG
                  have hGs : ∀ n x, G (n + 1) x = ∑ s', P x.1 x.2 s' * ∑ a, σ s' a * G n (s', a) := by
                    intro n x
                    simp only [hG, pow_succ', ← Matrix.mulVec_mulVec]
                    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
                    simp only [saTransition, Matrix.of_apply, Finset.mul_sum]
                    congr 1; ext s'; congr 1; ext a; ring
                  have hH : ∀ n u, ∑ a, σ u a * G n (u, a) = Matrix.mulVec (M ^ n) r u := by
                    intro n
                    induction n with
                    | zero => intro u; simp [hG, hr, InducedReward]
                    | succ n ih =>
                      intro u
                      simp_rw [hGs, ih]
                      rw [pow_succ', ← Matrix.mulVec_mulVec]
                      simp only [Matrix.mulVec, dotProduct, hM, stateMatrix, Matrix.of_apply, InducedTransition,
                        Finset.mul_sum, Finset.sum_mul]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun s' _ => ?_
                      rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                  have hq : ∀ n x, G (n + 1) x - ρ = ∑ s', P x.1 x.2 s' * v n s' := by
                    intro n x
                    rw [hGs]
                    simp only [hH, hv, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hP x.1 x.2).2, one_mul]
                  have hqsum : ∀ x, Summable (fun n => G (n + 1) x - ρ) := by
                    intro x
                    simp_rw [hq]
                    exact summable_sum fun s' _ => (hvsum s').mul_left _
                  have hdQ : ∀ x, diffQ P σ c0 x = c0 x.1 x.2 - ρ + ∑ s', P x.1 x.2 s' * V s' := by
                    intro x
                    have e : diffQ P σ c0 x = ∑' n, (G n x - ρ) := by
                      unfold diffQ
                      simp only [hρs, hG]
                    have hs : Summable (fun n => G n x - ρ) := (summable_nat_add_iff 1).mp (hqsum x)
                    rw [e, hs.tsum_eq_zero_add]
                    simp_rw [hq]
                    rw [Summable.tsum_finsetSum (fun s' _ => (hvsum s').mul_left _)]
                    simp only [hG, pow_zero, Matrix.one_mulVec, hV]
                    congr 1
                    exact Finset.sum_congr rfl fun s' _ => tsum_mul_left
                  refine ⟨V, hdQ, fun s => ?_⟩
                  have hσ1 : ∑ a, σ s a = 1 := (hpol k s).2
                  have hV0 : V s = v 0 s + ∑' n, v (n + 1) s := (hvsum s).tsum_eq_zero_add
                  have hv1 : ∀ n, v (n + 1) s = ∑ u, M s u * v n u := by
                    intro n
                    simp only [hv, pow_succ', ← Matrix.mulVec_mulVec, mul_sub, Finset.sum_sub_distrib,
                      ← Finset.sum_mul, hMrow', one_mul]
                    simp only [Matrix.mulVec, dotProduct]
                  simp_rw [hv1] at hV0
                  rw [Summable.tsum_finsetSum (fun u _ => (hvsum u).mul_left _)] at hV0
                  simp_rw [(hvsum _).tsum_mul_left] at hV0
                  rw [hV0, Finset.sum_congr rfl (fun a _ => by rw [hdQ (s, a)])]
                  simp only [hv, pow_zero, Matrix.one_mulVec, hr, InducedReward, mul_add, mul_sub,
                    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hσ1, one_mul, Finset.mul_sum]
                  simp only [hM, stateMatrix, Matrix.of_apply, InducedTransition, Finset.sum_mul]
                  rw [Finset.sum_comm (f := fun a s' => σ s a * (P s a s' * V s'))]
                  congr 1
                  exact Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun a _ => by rw [mul_assoc]; rfl
                obtain ⟨V, hQ1, hQ2⟩ := hPoisson
                set Q := diffQ P σ c0 with hQ
                set ψ : S → ℝ := fun s => ∑ a, Q (s, a) * (σ' s a - σ s a) + h s (σ' s) - h s (σ s) with hψ
                have hPDL : avgCost P σ' c1 s₀ - avgCost P σ c0 s₀ = ∑ s, ν' s * ψ s := by
                  have hψ' : ∀ s, ψ s = InducedReward σ' c1 s - ρ
                      + ∑ s', stateMatrix P σ' s s' * V s' - V s := by
                    intro s
                    have hσ'1 : ∑ a, σ' s a = 1 := (hpol (k+1) s).2
                    have e2 : ∑ a, Q (s, a) * σ s a = V s := by
                      rw [← hQ2 s]; congr 1; ext a; ring
                    have e1 : ∑ a, Q (s, a) * σ' s a = ∑ a, σ' s a * c s a + h s (σ s) - ρ
                        + ∑ s', stateMatrix P σ' s s' * V s' := by
                      have : ∀ a, Q (s, a) * σ' s a = σ' s a * c s a + h s (σ s) * σ' s a - ρ * σ' s a
                          + ∑ s', σ' s a * P s a s' * V s' := by
                        intro a
                        rw [hQ1]
                        simp only [hc0]
                        rw [add_mul, Finset.sum_mul]
                        have : ∑ i, P (s, a).1 (s, a).2 i * V i * σ' s a = ∑ s', σ' s a * P s a s' * V s' := by
                          congr 1; ext i; ring
                        rw [this]; ring
                      rw [Finset.sum_congr rfl (fun a _ => this a)]
                      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hσ'1]
                      rw [Finset.sum_comm]
                      simp only [stateMatrix, Matrix.of_apply, InducedTransition, Finset.sum_mul]
                      ring
                    have hsplit : ∑ a, Q (s, a) * (σ' s a - σ s a)
                        = ∑ a, Q (s, a) * σ' s a - ∑ a, Q (s, a) * σ s a := by
                      rw [← Finset.sum_sub_distrib]; congr 1; ext a; ring
                    have hr1 : InducedReward σ' c1 s = ∑ a, σ' s a * c s a + h s (σ' s) := by
                      simp only [InducedReward, hc1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hσ'1,
                        one_mul]
                    simp only [hψ]
                    rw [hsplit, e1, e2, hr1]
                    ring
                  simp_rw [hψ']
                  have hstat : ∀ s', ∑ s, ν' s * stateMatrix P σ' s s' = ν' s' := by
                    intro s'
                    have := congrFun hν'.2 s'
                    simpa [Matrix.vecMul, dotProduct] using this
                  have hν'1 : ∑ s, ν' s = 1 := hν'.1.2
                  have hdouble : ∑ s, ν' s * ∑ s', stateMatrix P σ' s s' * V s' = ∑ s', ν' s' * V s' := by
                    simp_rw [Finset.mul_sum]
                    rw [Finset.sum_comm]
                    congr 1; ext s'
                    rw [← hstat s', Finset.sum_mul]
                    congr 1; ext s; ring
                  have : ∑ s, ν' s * (InducedReward σ' c1 s - ρ + ∑ s', stateMatrix P σ' s s' * V s' - V s)
                      = ∑ s, ν' s * InducedReward σ' c1 s - ρ * ∑ s, ν' s
                        + ∑ s, ν' s * ∑ s', stateMatrix P σ' s s' * V s' - ∑ s, ν' s * V s := by
                    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
                    congr 1; congr 1; congr 1
                    exact Finset.sum_congr rfl (fun s _ => by ring)
                  rw [this, hdouble, hν'1, hρ', hρs]
                  ring
                set E := lam k * span (fun x => Qhat k ξ x - Q x) ^ 2 / 8 with hE
                set T : S → ℝ := fun s => ∑ a, Qhat k ξ (s, a) * (σ' s a - σ s a)
                        + h s (σ' s) - h s (σ s) + kl (σ' s) (σ s) / lam k with hT
                have hT0 : ∀ s, T s ≤ 0 := by
                  intro s
                  have hl := hlam k le_rfl
                  have h1 := (hstep k s).2 (σ s) (hpol k s)
                  have hkl0 : kl (σ s) (σ s) = 0 := by
                    unfold kl
                    apply Finset.sum_eq_zero
                    intro a _
                    by_cases ha : σ s a = 0
                    · simp [ha]
                    · simp [div_self ha]
                  rw [hkl0] at h1
                  have hsplit : ∑ a, Qhat k ξ (s, a) * (σ' s a - σ s a)
                      = ∑ a, Qhat k ξ (s, a) * σ' s a - ∑ a, Qhat k ξ (s, a) * σ s a := by
                    rw [← Finset.sum_sub_distrib]; congr 1; ext a; ring
                  have key : lam k * T s = lam k * (∑ a, Qhat k ξ (s, a) * σ' s a + h s (σ' s))
                      + kl (σ' s) (σ s) - lam k * (∑ a, Qhat k ξ (s, a) * σ s a + h s (σ s)) := by
                    simp only [hT, hsplit]; field_simp; ring
                  by_contra hc
                  push Not at hc
                  have := mul_pos hl hc
                  linarith
                have hψT : ∀ s, ψ s ≤ T s + E := by
                  intro s
                  have hl := hlam k le_rfl
                  set g : S × A → ℝ := fun x => Qhat k ξ x - Q x with hg
                  have hbdd : BddAbove (Set.range g) := (Set.finite_range g).bddAbove
                  have hbddb : BddBelow (Set.range g) := (Set.finite_range g).bddBelow
                  set Mx := ⨆ x, g x with hMx
                  set mn := ⨅ x, g x with hmn
                  have hsp : span g = Mx - mn := rfl
                  have hgle : ∀ x, g x ≤ Mx := fun x => le_ciSup hbdd x
                  have hgge : ∀ x, mn ≤ g x := fun x => ciInf_le hbddb x
                  set D := ∑ a, |σ' s a - σ s a| with hD
                  have hD0 : 0 ≤ D := Finset.sum_nonneg fun a _ => abs_nonneg _
                  have hpin := hpinsker (σ' s) (σ s) (hpol (k+1) s) (hpol k s) (hpos k le_rfl s)
                  have hδ0 : ∑ a, (σ' s a - σ s a) = 0 := by
                    rw [Finset.sum_sub_distrib, (hpol (k+1) s).2, (hpol k s).2]; ring
                  have hlin : -∑ a, g (s, a) * (σ' s a - σ s a) ≤ (Mx - mn) / 2 * D := by
                    have : ∑ a, g (s, a) * (σ' s a - σ s a)
                        = ∑ a, (g (s, a) - (Mx + mn) / 2) * (σ' s a - σ s a) := by
                      simp_rw [sub_mul (g _) _, Finset.sum_sub_distrib, ← Finset.mul_sum, hδ0]; ring
                    rw [this, hD, Finset.mul_sum, ← Finset.sum_neg_distrib]
                    apply Finset.sum_le_sum
                    intro a _
                    have h1 := hgle (s, a)
                    have h2 := hgge (s, a)
                    have : |g (s, a) - (Mx + mn) / 2| ≤ (Mx - mn) / 2 := by
                      rw [abs_le]; constructor <;> linarith
                    calc -((g (s, a) - (Mx + mn) / 2) * (σ' s a - σ s a))
                        ≤ |g (s, a) - (Mx + mn) / 2| * |σ' s a - σ s a| := by
                          rw [← abs_mul]; exact neg_le_abs _
                      _ ≤ (Mx - mn) / 2 * |σ' s a - σ s a| :=
                          mul_le_mul_of_nonneg_right this (abs_nonneg _)
                  have hψeq : ψ s = T s - kl (σ' s) (σ s) / lam k + -∑ a, g (s, a) * (σ' s a - σ s a) := by
                    simp only [hψ, hT, hg]
                    have : ∑ a, Q (s, a) * (σ' s a - σ s a) = ∑ a, Qhat k ξ (s, a) * (σ' s a - σ s a)
                        + -∑ a, (Qhat k ξ (s, a) - Q (s, a)) * (σ' s a - σ s a) := by
                      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]; congr 1; ext a; ring
                    rw [this]; ring
                  have hE' : E = lam k * (Mx - mn) ^ 2 / 8 := by rw [hE, ← hsp]
                  rw [hψeq, hE']
                  have hkl : D ^ 2 / (2 * lam k) ≤ kl (σ' s) (σ s) / lam k := by
                    rw [div_le_div_iff₀ (by positivity) hl]; nlinarith
                  have hsq : (Mx - mn) / 2 * D ≤ D ^ 2 / (2 * lam k) + lam k * (Mx - mn) ^ 2 / 8 := by
                    rw [← sub_nonneg]
                    have : D ^ 2 / (2 * lam k) + lam k * (Mx - mn) ^ 2 / 8 - (Mx - mn) / 2 * D
                        = (2 * D - lam k * (Mx - mn)) ^ 2 / (8 * lam k) := by
                      field_simp; ring
                    rw [this]; positivity
                  linarith
                have hνlb : ∀ s, 1 - Γ ≤ ν' s := hΓν σ' (hpol (k + 1)) ν' hν'
                have hsum : ∑ s, ν' s * ψ s ≤ (1 - Γ) * T s + E := by
                  have hν'1 : ∑ s, ν' s = 1 := hν'.1.2
                  have hν'0 : ∀ s, 0 ≤ ν' s := hν'.1.1
                  calc ∑ s, ν' s * ψ s ≤ ∑ s', ν' s' * (T s' + E) :=
                        Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hψT s') (hν'0 s')
                    _ = ∑ s', ν' s' * T s' + E := by
                        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hν'1, one_mul]
                    _ ≤ ν' s * T s + E := by
                        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
                        have : ∑ x ∈ Finset.univ.erase s, ν' x * T x ≤ 0 :=
                          Finset.sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (hν'0 x) (hT0 x)
                        linarith
                    _ ≤ (1 - Γ) * T s + E := by nlinarith [hνlb s, hT0 s]
                have h1Γ : 0 < 1 - Γ := by linarith
                rw [hPDL, div_le_iff₀ h1Γ]
                have : (T s + lam k * span (fun x => Qhat k ξ x - Q x) ^ 2 / (8 * (1 - Γ))) * (1 - Γ)
                    = (1 - Γ) * T s + E := by
                  rw [hE]; field_simp
                simp only [hT] at this
                linarith
