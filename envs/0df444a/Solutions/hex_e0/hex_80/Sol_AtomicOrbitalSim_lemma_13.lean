-- Prove2me | solution 1 for AtomicOrbitalSim.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:23:33.351032+00:00
-- url     : https://prove2.me/submissions/edb8b6a2-e638-4ac5-a2d4-c6d3b0f2af11

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
import Definitions.hex_fe.hex_79.Def_AtomicOrbitalSim_DecayClass

set_option autoImplicit false

open AtomicOrbitalSim MeasureTheory
open scoped Matrix.Norms.Frobenius

/-- Packing: disjoint balls of radius `δ/2` around the points within distance `s` of `r I`. -/
private lemma pack_card {d n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (hδ : 0 < δ)
    (hsep : IsSeparated r δ) (I : Fin n) (s : ℝ) (hs : 0 ≤ s) :
    ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) * (δ / 2) ^ d ≤ (s + δ / 2) ^ d := by
  set T := Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s) with hT
  have hδ2 : (0:ℝ) < δ / 2 := by positivity
  have hdisj : (T : Set (Fin n)).PairwiseDisjoint (fun J => Metric.ball (r J) (δ / 2)) := by
    intro J _ K _ hJK
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxJ hxK
    have h1 := hsep J K hJK
    rw [Metric.mem_ball] at hxJ hxK
    have h2 : dist (r J) (r K) ≤ dist x (r J) + dist x (r K) := dist_triangle_left _ _ _
    rw [dist_eq_norm] at h2
    linarith
  have hsub : (⋃ J ∈ T, Metric.ball (r J) (δ / 2)) ⊆ Metric.ball (r I) (s + δ / 2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨J, hJ, hxJ⟩ := hx
    rw [Metric.mem_ball] at hxJ ⊢
    have hJ' : ‖r I - r J‖ ≤ s := (Finset.mem_filter.mp hJ).2
    have h3 : dist (r J) (r I) = ‖r I - r J‖ := by rw [dist_eq_norm, norm_sub_rev]
    calc dist x (r I) ≤ dist x (r J) + dist (r J) (r I) := dist_triangle _ _ _
      _ < s + δ / 2 := by linarith
  have hvol := measure_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hsub
  rw [measure_biUnion_finset hdisj (fun J _ => measurableSet_ball)] at hvol
  simp only [Measure.addHaar_ball_of_pos volume _ hδ2, finrank_euclideanSpace_fin] at hvol
  rw [Measure.addHaar_ball_of_pos volume _ (by positivity : (0:ℝ) < s + δ / 2),
    finrank_euclideanSpace_fin, Finset.sum_const, nsmul_eq_mul] at hvol
  set V := (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1)
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hvol
  have h4 := (ENNReal.mul_le_mul_iff_left hV0 hVt).mp hvol
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4

private lemma count_bound {d n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (hδ : 0 < δ)
    (hsep : IsSeparated r δ) (I : Fin n) (A : Finset (Fin n)) (s : ℝ) (hs : δ ≤ s) :
    ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) ≤ (3 * s / δ) ^ d := by
  have hsub : A.filter (fun J => ‖r I - r J‖ < s) ⊆
      Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s) := by
    intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
    exact hJ.2.le
  have h1 : ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) ≤
      ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 := pack_card r δ hδ hsep I s (by linarith)
  have hδ2 : (0:ℝ) < (δ / 2) ^ d := by positivity
  have h3 : (s + δ / 2) ^ d ≤ (3 * s / δ) ^ d * (δ / 2) ^ d := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by linarith)
    have e : 3 * s / δ * (δ / 2) = 3 * s / 2 := by field_simp
    rw [e]
    linarith
  have h4 : ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) * (δ / 2) ^ d ≤
      (3 * s / δ) ^ d * (δ / 2) ^ d := by
    calc _ ≤ ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) * (δ / 2) ^ d :=
          mul_le_mul_of_nonneg_right h1 hδ2.le
      _ ≤ _ := h2.trans h3
  exact le_of_mul_le_mul_right h4 hδ2

private lemma exp_eq_integral (ζ : ℝ) (hζ : 0 < ζ) (c : ℝ) :
    Real.exp (-ζ * c) = ∫ s in Set.Ioi c, ζ * Real.exp (-ζ * s) := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -ζ < 0)]
  field_simp

private lemma gamma_int (a : ℝ) (ha : 0 < a) (d : ℕ) :
    ∫ s in Set.Ioi (0:ℝ), s ^ d * Real.exp (-(a * s)) = (1 / a) ^ (d + 1) * (Nat.factorial d : ℝ) := by
  have h1 : ∫ s in Set.Ioi (0:ℝ), s ^ d * Real.exp (-(a * s)) =
      ∫ s in Set.Ioi (0:ℝ), s ^ (((d : ℝ) + 1) - 1) * Real.exp (-(a * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [h1, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) ha, Real.Gamma_nat_eq_factorial,
    show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

private lemma part12 {d n : ℕ} (δ : ℝ) (hδ : 0 < δ) (r : Fin n → EuclideanSpace ℝ (Fin d))
    (hsep : IsSeparated r δ) (ζ : ℝ) (hζ : 0 < ζ) (r' : ℝ) (hr' : 0 ≤ r') (I : Fin n) :
    ∑ J ∈ Finset.univ.filter (fun J => J ≠ I ∧ r' ≤ ‖r I - r J‖), Real.exp (-ζ * ‖r I - r J‖) ≤
      2 * (Nat.factorial d : ℝ) * (6 / (δ * ζ)) ^ d * Real.exp (-ζ * r' / 2) := by
  set A := Finset.univ.filter (fun J => J ≠ I ∧ r' ≤ ‖r I - r J‖) with hA
  set g : ℝ → ℝ := fun s => ζ * Real.exp (-ζ * s) with hg
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -ζ < 0) 0).const_mul ζ
  have hterm : ∀ J ∈ A, Real.exp (-ζ * ‖r I - r J‖) =
      ∫ s in Set.Ioi 0, (Set.Ioi ‖r I - r J‖).indicator g s := by
    intro J _
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (norm_nonneg _))]
    exact exp_eq_integral ζ hζ _
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ (fun J _ => hg_int.indicator measurableSet_Ioi)]
  set C : ℝ := ζ * Real.exp (-ζ * r' / 2) * (3 / δ) ^ d with hC
  have hgam := gamma_int (ζ / 2) (by positivity) d
  have hbound_int : IntegrableOn (fun s : ℝ => C * (s ^ d * Real.exp (-(ζ / 2 * s)))) (Set.Ioi 0) := by
    apply Integrable.const_mul
    apply Integrable.of_integral_ne_zero
    rw [hgam]
    positivity
  calc ∫ s in Set.Ioi 0, ∑ J ∈ A, (Set.Ioi ‖r I - r J‖).indicator g s
      ≤ ∫ s in Set.Ioi 0, C * (s ^ d * Real.exp (-(ζ / 2 * s))) := by
        apply setIntegral_mono_on
        · exact integrable_finsetSum _ (fun J _ => hg_int.indicator measurableSet_Ioi)
        · exact hbound_int
        · exact measurableSet_Ioi
        · intro s hs
          have hs0 : 0 < s := hs
          have hsum : ∑ J ∈ A, (Set.Ioi ‖r I - r J‖).indicator g s =
              ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) * g s := by
            simp only [Set.indicator_apply, Set.mem_Ioi]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rw [hsum]
          by_cases hne : (A.filter (fun J => ‖r I - r J‖ < s)).Nonempty
          · obtain ⟨J₀, hJ₀⟩ := hne
            simp only [Finset.mem_filter, hA, Finset.mem_univ, true_and] at hJ₀
            have hδs : δ ≤ s := (hsep I J₀ (Ne.symm hJ₀.1.1)).trans hJ₀.2.le
            have hr's : r' < s := lt_of_le_of_lt hJ₀.1.2 hJ₀.2
            have hcnt := count_bound r δ hδ hsep I A s hδs
            have hgs : g s ≤ ζ * Real.exp (-ζ * r' / 2) * Real.exp (-(ζ / 2 * s)) := by
              simp only [hg]
              rw [mul_assoc, ← Real.exp_add]
              apply mul_le_mul_of_nonneg_left _ hζ.le
              apply Real.exp_le_exp.mpr
              nlinarith
            have hg0 : 0 ≤ g s := by simp only [hg]; positivity
            calc ((A.filter (fun J => ‖r I - r J‖ < s)).card : ℝ) * g s
                ≤ (3 * s / δ) ^ d * (ζ * Real.exp (-ζ * r' / 2) * Real.exp (-(ζ / 2 * s))) :=
                  mul_le_mul hcnt hgs hg0 (by positivity)
              _ = C * (s ^ d * Real.exp (-(ζ / 2 * s))) := by
                  rw [hC, show 3 * s / δ = (3 / δ) * s by ring, mul_pow]
                  ring
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            rw [hne, Finset.card_empty, Nat.cast_zero, zero_mul]
            positivity
    _ = 2 * (Nat.factorial d : ℝ) * (6 / (δ * ζ)) ^ d * Real.exp (-ζ * r' / 2) := by
        rw [integral_const_mul, hgam, hC]
        have hζ' : ζ ≠ 0 := hζ.ne'
        have hδ' : δ ≠ 0 := hδ.ne'
        rw [pow_succ, div_pow, div_pow, div_pow, div_pow, one_pow, mul_pow]
        have h6 : (6:ℝ) ^ d = 2 ^ d * 3 ^ d := by rw [← mul_pow]; norm_num
        rw [h6]
        field_simp


/-- The `(I, J)` block of a block matrix. -/
private def blk {n L : ℕ} {𝕜 : Type*} (S : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜)
    (I J : Fin n) : Matrix (Fin L) (Fin L) 𝕜 := fun i j => S (I, i) (J, j)

private lemma blockFrob_eq {n L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (S : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (I J : Fin n) :
    blockFrob S I J = ‖blk S I J‖ := by
  rw [blockFrob, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Real.rpow_two]
  rfl

private lemma blk_mul {n L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (I J : Fin n) :
    blk (A * B) I J = ∑ K, blk A I K * blk B K J := by
  ext i j
  simp [blk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

private lemma blockFrob_mul_le {n L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (I J : Fin n) :
    blockFrob (A * B) I J ≤ ∑ K, blockFrob A I K * blockFrob B K J := by
  rw [blockFrob_eq, blk_mul]
  calc ‖∑ K, blk A I K * blk B K J‖ ≤ ∑ K, ‖blk A I K * blk B K J‖ := norm_sum_le _ _
    _ ≤ ∑ K, ‖blk A I K‖ * ‖blk B K J‖ :=
        Finset.sum_le_sum (fun K _ => Matrix.frobenius_norm_mul _ _)
    _ = ∑ K, blockFrob A I K * blockFrob B K J := by simp only [blockFrob_eq]

theorem solution {𝕜 : Type*} [RCLike 𝕜] (d L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L) (ζ β δ ζ' : ℝ)
    (hζ : 0 < ζ) (hβ : 0 < β) (hδ : 0 < δ) (hζ'0 : 0 < ζ') (hζ' : ζ' < ζ) (n : ℕ)
    (r : Fin n → EuclideanSpace ℝ (Fin d)) (hsep : IsSeparated r δ)
    (S : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (hS : DecayBound r ζ β S)
    (k : ℕ) (hk : 1 ≤ k) :
    DecayBound r ζ' (β * ((L : ℝ) * β * (1 + cDecay (ζ - ζ') δ d)) ^ (k - 1)) (S ^ k) := by
  set c := cDecay (ζ - ζ') δ d with hc
  have hdz : 0 < ζ - ζ' := by linarith
  have hc0 : 0 ≤ c := by
    rw [hc, cDecay]
    positivity
  set R := (L : ℝ) * β * (1 + c) with hR
  have hR0 : 0 ≤ R := by positivity
  have hsumK : ∀ J : Fin n, ∑ K, Real.exp (-(ζ - ζ') * ‖r K - r J‖) ≤ 1 + c := by
    intro J
    have h12 := part12 δ hδ r hsep (ζ - ζ') hdz 0 le_rfl J
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J)]
    simp only [sub_self, norm_zero, mul_zero, Real.exp_zero]
    have hfilter : Finset.univ.erase J =
        Finset.univ.filter (fun K => K ≠ J ∧ (0:ℝ) ≤ ‖r J - r K‖) := by
      ext K
      simp
    rw [hfilter]
    have hswap : ∑ K ∈ Finset.univ.filter (fun K => K ≠ J ∧ (0:ℝ) ≤ ‖r J - r K‖),
        Real.exp (-(ζ - ζ') * ‖r K - r J‖) =
        ∑ K ∈ Finset.univ.filter (fun K => K ≠ J ∧ (0:ℝ) ≤ ‖r J - r K‖),
        Real.exp (-(ζ - ζ') * ‖r J - r K‖) :=
      Finset.sum_congr rfl (fun K _ => by rw [norm_sub_rev])
    rw [hswap]
    have h12' : ∑ K ∈ Finset.univ.filter (fun K => K ≠ J ∧ (0:ℝ) ≤ ‖r J - r K‖),
        Real.exp (-(ζ - ζ') * ‖r J - r K‖) ≤ c := by
      have e : 2 * (Nat.factorial d : ℝ) * (6 / (δ * (ζ - ζ'))) ^ d * Real.exp (-(ζ - ζ') * 0 / 2)
          = c := by
        rw [hc, cDecay]
        simp
      rw [← e]
      exact h12
    linarith
  induction k, hk using Nat.le_induction with
  | base =>
    intro I J
    simp only [pow_one, Nat.sub_self, pow_zero, mul_one]
    calc blockFrob S I J ≤ (L : ℝ) * β * Real.exp (-ζ * ‖r I - r J‖) := hS I J
      _ ≤ (L : ℝ) * β * Real.exp (-ζ' * ‖r I - r J‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        nlinarith [norm_nonneg (r I - r J)]
  | succ k hk ih =>
    intro I J
    rw [pow_succ]
    have hb : ∀ K, 0 ≤ blockFrob (S ^ k) I K := fun K => Real.sqrt_nonneg _
    have hpt : ∀ K, ((L : ℝ) * (β * R ^ (k - 1)) * Real.exp (-ζ' * ‖r I - r K‖)) *
        ((L : ℝ) * β * Real.exp (-ζ * ‖r K - r J‖)) ≤
        ((L : ℝ) * (β * R ^ (k - 1)) * ((L : ℝ) * β)) *
          (Real.exp (-ζ' * ‖r I - r J‖) * Real.exp (-(ζ - ζ') * ‖r K - r J‖)) := by
      intro K
      have htri : ‖r I - r J‖ ≤ ‖r I - r K‖ + ‖r K - r J‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hexp : Real.exp (-ζ' * ‖r I - r K‖) * Real.exp (-ζ * ‖r K - r J‖) ≤
          Real.exp (-ζ' * ‖r I - r J‖) * Real.exp (-(ζ - ζ') * ‖r K - r J‖) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      have hpos : 0 ≤ (L : ℝ) * (β * R ^ (k - 1)) * ((L : ℝ) * β) := by positivity
      calc ((L : ℝ) * (β * R ^ (k - 1)) * Real.exp (-ζ' * ‖r I - r K‖)) *
            ((L : ℝ) * β * Real.exp (-ζ * ‖r K - r J‖))
          = ((L : ℝ) * (β * R ^ (k - 1)) * ((L : ℝ) * β)) *
            (Real.exp (-ζ' * ‖r I - r K‖) * Real.exp (-ζ * ‖r K - r J‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp hpos
    calc blockFrob (S ^ k * S) I J ≤ ∑ K, blockFrob (S ^ k) I K * blockFrob S K J :=
          blockFrob_mul_le _ _ _ _
      _ ≤ ∑ K, ((L : ℝ) * (β * R ^ (k - 1)) * Real.exp (-ζ' * ‖r I - r K‖)) *
            ((L : ℝ) * β * Real.exp (-ζ * ‖r K - r J‖)) := by
          apply Finset.sum_le_sum
          intro K _
          exact mul_le_mul (ih I K) (hS K J) (Real.sqrt_nonneg _) (by positivity)
      _ ≤ ∑ K, ((L : ℝ) * (β * R ^ (k - 1)) * ((L : ℝ) * β)) *
            (Real.exp (-ζ' * ‖r I - r J‖) * Real.exp (-(ζ - ζ') * ‖r K - r J‖)) :=
          Finset.sum_le_sum (fun K _ => hpt K)
      _ = ((L : ℝ) * (β * R ^ (k - 1)) * ((L : ℝ) * β)) * Real.exp (-ζ' * ‖r I - r J‖) *
            ∑ K, Real.exp (-(ζ - ζ') * ‖r K - r J‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun K _ => ?_)
          ring
      _ ≤ ((L : ℝ) * (β * R ^ (k - 1)) * ((L : ℝ) * β)) * Real.exp (-ζ' * ‖r I - r J‖) *
            (1 + c) := mul_le_mul_of_nonneg_left (hsumK J) (by positivity)
      _ = (L : ℝ) * (β * R ^ (k + 1 - 1)) * Real.exp (-ζ' * ‖r I - r J‖) := by
          have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
          rw [hk1, pow_succ, hR]
          ring
