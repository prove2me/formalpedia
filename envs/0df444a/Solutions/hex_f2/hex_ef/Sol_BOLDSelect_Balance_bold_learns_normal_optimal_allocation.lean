-- Prove2me | solution 1 for BOLDSelect.Balance.bold_learns_normal_optimal_allocation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:11:13.61782+00:00
-- url     : https://prove2.me/submissions/cc70aa94-299c-451b-9521-86f9f026a25f

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_01.hex_2a.Thm_BOLDSelect_Balance_bold_learns_normal_optimality_conditions
import Theorems.hex_47.hex_7c.Thm_BOLDSelect_Balance_bold_sample_sizes_same_order_gaussian
import Theorems.hex_b9.hex_93.Thm_BOLDSelect_Balance_bold_consistency_gaussian
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum
import Theorems.hex_07.hex_c1.Thm_BOLDSelect_Balance_normal_balance_solution_unique

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

open Finset

/-- same-order sample sizes give a uniform lower bound on the sampling proportions -/
lemma alloc_lower {M : ℕ} (N : ℕ → Fin M → ℕ) (hsum : ∀ n, ∑ x, N n x = n)
    (hpos : ∀ᶠ n in atTop, ∀ x, 1 ≤ N n x)
    (hord : ∀ x y, limsup (fun n => (N n x : ℝ≥0∞) / (N n y : ℝ≥0∞)) atTop < ⊤) :
    ∃ c : Fin M → ℝ, (∀ x, 0 < c x) ∧ ∀ᶠ n in atTop, ∀ x, c x * n ≤ N n x := by
  have hC : ∀ y x, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, (N n y : ℝ) ≤ C * N n x := by
    intro y x
    obtain ⟨b, hb1, hb2⟩ := exists_between (hord y x)
    have hev : ∀ᶠ n in atTop, (N n y : ℝ≥0∞) / (N n x : ℝ≥0∞) < b :=
      eventually_lt_of_limsup_lt hb1
    refine ⟨b.toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [hev, hpos] with n hn hn1
    have hx0 : (N n x : ℝ≥0∞) ≠ 0 := by
      have := hn1 x; exact_mod_cast (by omega : N n x ≠ 0)
    have h1 : (N n y : ℝ≥0∞) < b * N n x :=
      (ENNReal.div_lt_iff (Or.inl hx0) (Or.inl (ENNReal.natCast_ne_top _))).1 hn
    have h2 : (N n y : ℝ≥0∞) ≤ ENNReal.ofReal (b.toReal * N n x) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb2.ne,
        ENNReal.ofReal_natCast]
      exact h1.le
    have h3 := (ENNReal.le_ofReal_iff_toReal_le (ENNReal.natCast_ne_top _)
      (by positivity)).1 h2
    simpa using h3
  choose C hC0 hCev using hC
  refine ⟨fun x => 1 / (∑ y, C y x + 1), fun x => by
    have : 0 ≤ ∑ y, C y x := sum_nonneg fun y _ => hC0 y x
    positivity, ?_⟩
  have hall : ∀ᶠ n in atTop, ∀ y x, (N n y : ℝ) ≤ C y x * N n x := by
    rw [eventually_all]; intro y; rw [eventually_all]; intro x; exact hCev y x
  filter_upwards [hall] with n hn x
  have hK : 0 < ∑ y, C y x + 1 := by
    have : 0 ≤ ∑ y, C y x := sum_nonneg fun y _ => hC0 y x
    linarith
  have hn' : (n : ℝ) ≤ (∑ y, C y x + 1) * N n x := by
    have e : (n : ℝ) = ∑ y, (N n y : ℝ) := by exact_mod_cast (hsum n).symm
    rw [e, add_mul, one_mul, sum_mul]
    have := sum_le_sum fun y (_ : y ∈ univ) => hn y x
    have h0 : (0 : ℝ) ≤ N n x := Nat.cast_nonneg _
    linarith
  rw [one_div, inv_mul_le_iff₀ hK]
  linarith

lemma alloc_alg8 (a c sx sy sz px py pz n : ℝ) (hn : n ≠ 0) (hpx : px ≠ 0) (hpy : py ≠ 0)
    (hpz : pz ≠ 0) :
    (a / (sx / (n * px) + sy / (n * py))) / (c / (sx / (n * px) + sz / (n * pz))) =
      (a / (sx / px + sy / py)) / (c / (sx / px + sz / pz)) := by
  have e1 : sx / (n * px) + sy / (n * py) = (sx / px + sy / py) / n := by field_simp
  have e2 : sx / (n * px) + sz / (n * pz) = (sx / px + sz / pz) / n := by field_simp
  rw [e1, e2, div_div_eq_mul_div a _ n, div_div_eq_mul_div c _ n, mul_div_right_comm a n,
    mul_div_right_comm c n, mul_div_mul_right _ _ hn]

lemma alloc_alg7 {M : ℕ} (S : Finset (Fin M)) (N s : Fin M → ℝ) (xstar : Fin M) (n : ℝ)
    (hn : n ≠ 0) :
    (∑ x ∈ S, (N x / n) ^ 2 / s x) / ((N xstar / n) ^ 2 / s xstar) =
      (∑ x ∈ S, N x ^ 2 / s x) / (N xstar ^ 2 / s xstar) := by
  have e1 : ∑ x ∈ S, (N x / n) ^ 2 / s x = (∑ x ∈ S, N x ^ 2 / s x) / n ^ 2 := by
    rw [sum_div]; refine sum_congr rfl fun x _ => ?_; ring
  have e2 : (N xstar / n) ^ 2 / s xstar = (N xstar ^ 2 / s xstar) / n ^ 2 := by ring
  rw [e1, e2, div_div_div_cancel_right₀ (pow_ne_zero 2 hn)]

/-- every subsequential limit of the sampling proportions solves (7)–(8) -/
lemma alloc_limit {M : ℕ} (μ s : Fin M → ℝ) (xstar : Fin M) (hs : ∀ x, 0 < s x)
    (hμ : ∀ x, x ≠ xstar → μ x < μ xstar) (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ)
    (hsum : ∀ n, ∑ x, N n x = n) (c : Fin M → ℝ) (hc : ∀ x, 0 < c x)
    (hlow : ∀ᶠ n in atTop, ∀ x, c x * n ≤ N n x)
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (h7l : Tendsto (fun n => (∑ x ∈ univ.erase xstar, (N n x : ℝ) ^ 2 / s x) /
      ((N n xstar : ℝ) ^ 2 / s xstar)) atTop (𝓝 1))
    (h8l : ∀ y z, y ≠ xstar → z ≠ xstar → Tendsto (fun n =>
      ((θ n y - θ n xstar) ^ 2 / (s xstar / N n xstar + s y / N n y)) /
      ((θ n z - θ n xstar) ^ 2 / (s xstar / N n xstar + s z / N n z))) atTop (𝓝 1))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (q : Fin M → ℝ)
    (hq : Tendsto (fun k => fun x => (N (ψ k) x : ℝ) / ψ k) atTop (𝓝 q)) :
    (∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧
      q xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, q x ^ 2 / s x ∧
      ∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / (s xstar / q xstar + s x / q x) =
        (μ y - μ xstar) ^ 2 / (s xstar / q xstar + s y / q y) := by
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hqx : ∀ x, Tendsto (fun k => (N (ψ k) x : ℝ) / ψ k) atTop (𝓝 (q x)) := fun x =>
    tendsto_pi_nhds.1 hq x
  have hψpos : ∀ᶠ k in atTop, (0 : ℝ) < ψ k := by
    filter_upwards [hψt.eventually_ge_atTop 1] with k hk
    exact_mod_cast (by omega : 0 < ψ k)
  have hlowk : ∀ᶠ k in atTop, ∀ x, c x * ψ k ≤ N (ψ k) x := hψt.eventually hlow
  -- positivity
  have hpos : ∀ x, 0 < q x := fun x => by
    have : c x ≤ q x := by
      refine ge_of_tendsto (hqx x) ?_
      filter_upwards [hlowk, hψpos] with k hk hk0
      rw [le_div_iff₀ hk0]; exact hk x
    linarith [hc x]
  have hNpos : ∀ᶠ k in atTop, ∀ x, (0 : ℝ) < N (ψ k) x := by
    filter_upwards [hlowk, hψpos] with k hk hk0 x
    have := hk x; have := hc x; nlinarith
  -- sum
  have hsumq : ∑ x, q x = 1 := by
    have h1 : Tendsto (fun k => ∑ x, (N (ψ k) x : ℝ) / ψ k) atTop (𝓝 (∑ x, q x)) :=
      tendsto_finsetSum _ fun x _ => hqx x
    have h2 : Tendsto (fun k => ∑ x, (N (ψ k) x : ℝ) / ψ k) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hψpos] with k hk
      rw [← sum_div]
      have : (∑ x, (N (ψ k) x : ℝ)) = ψ k := by exact_mod_cast hsum (ψ k)
      rw [this, div_self hk.ne']
    exact tendsto_nhds_unique h1 h2
  have hq0 := hpos xstar
  refine ⟨hpos, hsumq, ?_, ?_⟩
  · -- total balance (7)
    have hlim : Tendsto (fun k => (∑ x ∈ univ.erase xstar, ((N (ψ k) x : ℝ) / ψ k) ^ 2 / s x) /
        (((N (ψ k) xstar : ℝ) / ψ k) ^ 2 / s xstar)) atTop
        (𝓝 ((∑ x ∈ univ.erase xstar, q x ^ 2 / s x) / (q xstar ^ 2 / s xstar))) := by
      refine Tendsto.div (tendsto_finsetSum _ fun x _ => ((hqx x).pow 2).div_const _)
        (((hqx xstar).pow 2).div_const _) ?_
      have := hs xstar; positivity
    have h1 : Tendsto (fun k => (∑ x ∈ univ.erase xstar, ((N (ψ k) x : ℝ) / ψ k) ^ 2 / s x) /
        (((N (ψ k) xstar : ℝ) / ψ k) ^ 2 / s xstar)) atTop (𝓝 1) := by
      refine (h7l.comp hψt).congr' ?_
      filter_upwards [hψpos] with k hk
      exact (alloc_alg7 _ (fun x => (N (ψ k) x : ℝ)) s xstar _ hk.ne').symm
    have heq := tendsto_nhds_unique hlim h1
    have hd : q xstar ^ 2 / s xstar ≠ 0 := by have := hs xstar; positivity
    rw [div_eq_one_iff_eq hd] at heq
    exact heq.symm
  · -- individual balance (8)
    intro y z hy hz
    have hden : ∀ w, 0 < s xstar / q xstar + s w / q w := fun w => by
      have := hs xstar; have := hs w; have := hpos w; positivity
    have hdz : (μ z - μ xstar) ^ 2 / (s xstar / q xstar + s z / q z) ≠ 0 := by
      have : μ z - μ xstar ≠ 0 := sub_ne_zero.2 (hμ z hz).ne
      have := hden z; positivity
    have hθk : ∀ w, Tendsto (fun k => θ (ψ k) w) atTop (𝓝 (μ w)) := fun w => (hθ w).comp hψt
    have hD : ∀ w, Tendsto (fun k => s xstar / ((N (ψ k) xstar : ℝ) / ψ k) +
        s w / ((N (ψ k) w : ℝ) / ψ k)) atTop (𝓝 (s xstar / q xstar + s w / q w)) := fun w =>
      (tendsto_const_nhds.div (hqx xstar) hq0.ne').add
        (tendsto_const_nhds.div (hqx w) (hpos w).ne')
    have hlim : Tendsto (fun k =>
        ((θ (ψ k) y - θ (ψ k) xstar) ^ 2 / (s xstar / ((N (ψ k) xstar : ℝ) / ψ k) +
          s y / ((N (ψ k) y : ℝ) / ψ k))) /
        ((θ (ψ k) z - θ (ψ k) xstar) ^ 2 / (s xstar / ((N (ψ k) xstar : ℝ) / ψ k) +
          s z / ((N (ψ k) z : ℝ) / ψ k)))) atTop
        (𝓝 (((μ y - μ xstar) ^ 2 / (s xstar / q xstar + s y / q y)) /
          ((μ z - μ xstar) ^ 2 / (s xstar / q xstar + s z / q z)))) := by
      refine Tendsto.div ?_ ?_ hdz
      · exact (((hθk y).sub (hθk xstar)).pow 2).div (hD y) (hden y).ne'
      · exact (((hθk z).sub (hθk xstar)).pow 2).div (hD z) (hden z).ne'
    have h1 : Tendsto (fun k =>
        ((θ (ψ k) y - θ (ψ k) xstar) ^ 2 / (s xstar / ((N (ψ k) xstar : ℝ) / ψ k) +
          s y / ((N (ψ k) y : ℝ) / ψ k))) /
        ((θ (ψ k) z - θ (ψ k) xstar) ^ 2 / (s xstar / ((N (ψ k) xstar : ℝ) / ψ k) +
          s z / ((N (ψ k) z : ℝ) / ψ k)))) atTop (𝓝 1) := by
      refine ((h8l y z hy hz).comp hψt).congr' ?_
      filter_upwards [hψpos, hNpos] with k hk hN
      simp only [Function.comp]
      have e : ∀ w, (N (ψ k) w : ℝ) = (ψ k : ℝ) * ((N (ψ k) w : ℝ) / ψ k) := fun w => by
        rw [mul_div_cancel₀ _ hk.ne']
      rw [e xstar, e y, e z]
      rw [alloc_alg8 _ _ _ _ _ _ _ _ _ hk.ne' (div_pos (hN xstar) hk).ne'
        (div_pos (hN y) hk).ne' (div_pos (hN z) hk).ne']
      simp only [mul_div_cancel₀ _ hk.ne']
    have heq := tendsto_nhds_unique hlim h1
    rw [div_eq_one_iff_eq hdz] at heq
    exact heq

/-- the sampling proportions converge to a solution of (7)–(8), provided such solutions are unique -/
lemma alloc_path {M : ℕ} (μ s : Fin M → ℝ) (xstar : Fin M) (hs : ∀ x, 0 < s x)
    (hμ : ∀ x, x ≠ xstar → μ x < μ xstar) (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ)
    (hsum : ∀ n, ∑ x, N n x = n) (c : Fin M → ℝ) (hc : ∀ x, 0 < c x)
    (hlow : ∀ᶠ n in atTop, ∀ x, c x * n ≤ N n x)
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (h7l : Tendsto (fun n => (∑ x ∈ univ.erase xstar, (N n x : ℝ) ^ 2 / s x) /
      ((N n xstar : ℝ) ^ 2 / s xstar)) atTop (𝓝 1))
    (h8l : ∀ y z, y ≠ xstar → z ≠ xstar → Tendsto (fun n =>
      ((θ n y - θ n xstar) ^ 2 / (s xstar / N n xstar + s y / N n y)) /
      ((θ n z - θ n xstar) ^ 2 / (s xstar / N n xstar + s z / N n z))) atTop (𝓝 1))
    (huniq : ∀ α β : Fin M → ℝ,
      ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
        α xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, α x ^ 2 / s x ∧
        ∀ x y, x ≠ xstar → y ≠ xstar →
          (μ x - μ xstar) ^ 2 / (s xstar / α xstar + s x / α x) =
          (μ y - μ xstar) ^ 2 / (s xstar / α xstar + s y / α y)) →
      ((∀ x, 0 < β x) ∧ ∑ x, β x = 1 ∧
        β xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, β x ^ 2 / s x ∧
        ∀ x y, x ≠ xstar → y ≠ xstar →
          (μ x - μ xstar) ^ 2 / (s xstar / β xstar + s x / β x) =
          (μ y - μ xstar) ^ 2 / (s xstar / β xstar + s y / β y)) → α = β) :
    ∃ α : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
        α xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, α x ^ 2 / s x ∧
        ∀ x y, x ≠ xstar → y ≠ xstar →
          (μ x - μ xstar) ^ 2 / (s xstar / α xstar + s x / α x) =
          (μ y - μ xstar) ^ 2 / (s xstar / α xstar + s y / α y)) ∧
      Tendsto (fun n => fun x => (N n x : ℝ) / n) atTop (𝓝 α) := by
  set K : Set (Fin M → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ n, (fun x => (N n x : ℝ) / n) ∈ K := fun n => by
    intro x _
    have hle : N n x ≤ n := by
      have := single_le_sum (f := fun y => N n y) (fun _ _ => Nat.zero_le _) (mem_univ x)
      rwa [hsum n] at this
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast hle
  have hprop : ∀ q ∈ K, MapClusterPt q atTop (fun n => fun x => (N n x : ℝ) / n) →
      ((∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧
        q xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, q x ^ 2 / s x ∧
        ∀ x y, x ≠ xstar → y ≠ xstar →
          (μ x - μ xstar) ^ 2 / (s xstar / q xstar + s x / q x) =
          (μ y - μ xstar) ^ 2 / (s xstar / q xstar + s y / q y)) := fun q _ hq => by
    obtain ⟨ψ, hψ, hψq⟩ := hq.tendsto_subseq
    exact alloc_limit μ s xstar hs hμ N θ hsum c hc hlow hθ h7l h8l ψ hψ q hψq
  obtain ⟨q0, hq0K, hq0⟩ := hKc.exists_mapClusterPt (f := atTop)
    (u := fun n => fun x => (N n x : ℝ) / n) (by
      rw [map_le_iff_le_comap, ← tendsto_iff_comap]
      exact tendsto_principal.2 (Eventually.of_forall hmem))
  have h0 := hprop q0 hq0K hq0
  refine ⟨q0, h0, hKc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) ?_⟩
  intro q hqK hq
  exact huniq q q0 (hprop q hqK hq) h0

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ) ∧
      (∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
        (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y)) ∧
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by
  have hsr : ∀ x, 0 < (s x : ℝ) := fun x => by
    have := hs x; positivity
  have hmain := bold_learns_normal_optimality_conditions hM P Fam s hs hFam μ hμ xstar hxstar
    W hW θ0 X hX
  have hord := bold_sample_sizes_same_order_gaussian hM P Fam s hs hFam μ hμ W hW θ0 X hX
  have hcons := bold_consistency_gaussian hM P Fam s hs hFam μ hμ W hW θ0 X hX
  have hslln : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ))
      atTop (𝓝 (μ x)) := by
    rw [ae_all_iff]; intro x
    have hint : Integrable (W x 0) P := by
      have h1 : Integrable id (P.map (W x 0)) := by
        rw [hW.law x 0, hFam]
        exact (memLp_one_iff_integrable).1 (memLp_id_gaussianReal (μ := μ x) (v := s x) 1)
      exact (integrable_map_measure aestronglyMeasurable_id
        (hW.meas x 0).aemeasurable).1 h1
    have hindep : Pairwise (Function.onFun (fun f g => IndepFun f g P) (fun k => W x k)) := by
      intro i j hij
      have := hW.indep.indepFun (i := (x, i)) (j := (x, j)) (by simpa using hij)
      exact this
    have hident : ∀ i, IdentDistrib (W x i) (W x 0) P P := fun i =>
      { aemeasurable_fst := (hW.meas x i).aemeasurable
        aemeasurable_snd := (hW.meas x 0).aemeasurable
        map_eq := by rw [hW.law x i, hW.law x 0] }
    have hmean : P[W x 0] = μ x := by
      have : ∫ ω, W x 0 ω ∂P = ∫ t, t ∂(P.map (W x 0)) := by
        exact (integral_map (f := fun t : ℝ => t) (hW.meas x 0).aemeasurable
          aestronglyMeasurable_id).symm
      rw [this, hW.law x 0, hFam]
      exact integral_id_gaussianReal
    filter_upwards [strong_law_ae (fun k => W x k) hint hindep hident] with ω hω
    rw [hmean] at hω
    refine hω.congr (fun k => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  -- uniqueness of the solution of (7)–(8)
  have huniq : ∀ α β : Fin M → ℝ,
      ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
        α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ) ∧
        ∀ x y, x ≠ xstar → y ≠ xstar →
          (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
          (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y)) →
      ((∀ x, 0 < β x) ∧ ∑ x, β x = 1 ∧
        β xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, β x ^ 2 / (s x : ℝ) ∧
        ∀ x y, x ≠ xstar → y ≠ xstar →
          (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / β xstar + (s x : ℝ) / β x) =
          (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / β xstar + (s y : ℝ) / β y)) → α = β :=
    fun α β hα hβ => normal_balance_solution_unique μ (fun x => (s x : ℝ)) α β xstar hsr hxstar
      hα.1 hα.2.1 hα.2.2.1 hα.2.2.2 hβ.1 hβ.2.1 hβ.2.2.1 hβ.2.2.2
  -- pathwise convergence to some solution
  have hpath : ∀ᵐ ω ∂P, ∃ α : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
        α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ) ∧
        ∀ x y, x ≠ xstar → y ≠ xstar →
          (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
          (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y)) ∧
      Tendsto (fun n => fun x => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 α) := by
    filter_upwards [hmain, hord, hcons, hslln] with ω h1 h2 h3 h4
    set N := fun n => sampleCount (fun m => X m ω) n with hN
    have hsum : ∀ n, ∑ x, N n x = n := fun n => sampleCount_sum _ n
    have hpos : ∀ᶠ n in atTop, ∀ x, 1 ≤ N n x := by
      rw [eventually_all]; intro x; exact (h3 x).eventually_ge_atTop 1
    obtain ⟨c, hc, hlow⟩ := alloc_lower N hsum hpos h2
    exact alloc_path μ (fun x => (s x : ℝ)) xstar hsr hxstar N
      (fun n => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) hsum c hc hlow
      (fun x => sampleMean_tendsto θ0 _ _ x (μ x) (h4 x) (h3 x)) h1.1 h1.2 huniq
  have : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω0, α, hα, -⟩ := hpath.exists
  refine ⟨α, hα.1, hα.2.1, hα.2.2.1, hα.2.2.2, ?_⟩
  filter_upwards [hpath] with ω ⟨β, hβ, hβt⟩
  have := huniq β α hβ hα
  subst this
  exact fun x => tendsto_pi_nhds.1 hβt x

