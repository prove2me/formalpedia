-- Prove2me | solution 1 for BourgainUnion.Euclidean.theorem_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:48.853929+00:00
-- url     : https://prove2.me/submissions/11ed44ce-d690-4866-835b-dbf8283cedf7

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Definitions.hex_96.hex_f8.Def_BourgainUnion_Euclidean_VoronoiModel
import Theorems.hex_35.hex_df.Thm_BourgainUnion_Euclidean_theorem_2_6
import Theorems.hex_35.hex_e6.Thm_BourgainUnion_Euclidean_Route_hyperplane_collapse
import Theorems.hex_c7.hex_cf.Thm_HilbertEmbedding_exists_linearIsometry_l2

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section


namespace COMB

open Finset

/-- weight of a subset under independent inclusion with probability `p`. -/
def wt (k : ℕ) (p : ℝ) (A : Finset (Fin k)) : ℝ := p ^ A.card * (1 - p) ^ (k - A.card)

lemma wt_nonneg (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin k)) :
    0 ≤ wt k p A := by
  unfold wt; have : 0 ≤ 1 - p := by linarith
  positivity

lemma sum_wt (k : ℕ) (p : ℝ) : ∑ A : Finset (Fin k), wt k p A = 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow p (1 - p) (Finset.univ : Finset (Fin k))
  rw [Finset.powerset_univ] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold wt
  rw [h]; simp

lemma box (k : ℕ) (p : ℝ) (T : Finset (Fin k)) (i : Fin k) (hi : i ∈ T) :
    ∑ A : Finset (Fin k), (if A ∩ T = {i} then wt k p A else 0) = p * (1 - p) ^ (T.card - 1) := by
  classical
  have h := Finset.prod_add (s := (Finset.univ : Finset (Fin k)))
    (fun j => if j ∈ T ∧ j ≠ i then (0:ℝ) else p) (fun j => if j = i then (0:ℝ) else 1 - p)
  rw [Finset.powerset_univ] at h
  have hterm : ∀ t : Finset (Fin k),
      (∏ j ∈ t, (if j ∈ T ∧ j ≠ i then (0:ℝ) else p)) *
        ∏ j ∈ Finset.univ \ t, (if j = i then (0:ℝ) else 1 - p) =
      if t ∩ T = {i} then wt k p t else 0 := by
    intro t
    by_cases ht : t ∩ T = {i}
    · rw [if_pos ht]
      have hit : i ∈ t := by
        have : i ∈ t ∩ T := by rw [ht]; exact Finset.mem_singleton_self _
        exact (Finset.mem_inter.1 this).1
      have h1 : ∏ j ∈ t, (if j ∈ T ∧ j ≠ i then (0:ℝ) else p) = p ^ t.card := by
        rw [Finset.prod_congr rfl (g := fun _ => p), Finset.prod_const]
        intro j hj
        rw [if_neg]
        rintro ⟨hjT, hji⟩
        have : j ∈ t ∩ T := Finset.mem_inter.2 ⟨hj, hjT⟩
        rw [ht, Finset.mem_singleton] at this
        exact hji this
      have h2 : ∏ j ∈ Finset.univ \ t, (if j = i then (0:ℝ) else 1 - p) =
          (1 - p) ^ (k - t.card) := by
        rw [Finset.prod_congr rfl (g := fun _ => 1 - p), Finset.prod_const]
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
        intro j hj
        rw [if_neg]
        rintro rfl
        exact (Finset.mem_sdiff.1 hj).2 hit
      rw [h1, h2]; rfl
    · rw [if_neg ht]
      by_cases hit : i ∈ t
      · have : ∃ j ∈ t, j ∈ T ∧ j ≠ i := by
          by_contra hcon
          push Not at hcon
          apply ht
          ext j
          simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨hjt, hjT⟩; exact hcon j hjt hjT
          · rintro rfl; exact ⟨hit, hi⟩
        obtain ⟨j, hjt, hjT, hji⟩ := this
        rw [Finset.prod_eq_zero hjt (by simp [hjT, hji]), zero_mul]
      · apply mul_eq_zero_of_right
        exact Finset.prod_eq_zero (i := i) (by simp [hit]) (by simp)
  have hlhs : ∏ j, ((if j ∈ T ∧ j ≠ i then (0:ℝ) else p) + (if j = i then (0:ℝ) else 1 - p)) =
      p * (1 - p) ^ (T.card - 1) := by
    have : ∀ j, ((if j ∈ T ∧ j ≠ i then (0:ℝ) else p) + (if j = i then (0:ℝ) else 1 - p)) =
        if j ∈ T then (if j = i then p else 1 - p) else 1 := by
      intro j
      by_cases hjT : j ∈ T <;> by_cases hji : j = i
      · subst hji; simp [hjT]
      · simp [hjT, hji]
      · subst hji; exact absurd hi hjT
      · simp [hjT, hji]
    simp_rw [this]
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.mul_prod_erase T _ hi, if_pos rfl,
      Finset.prod_congr rfl (g := fun _ => 1 - p), Finset.prod_const, Finset.card_erase_of_mem hi]
    intro j hj
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [hlhs] at h
  rw [h]
  exact (Finset.sum_congr rfl (fun t _ => hterm t)).symm

/-- `hv n = min(q, n-th smallest value of g)`; equal to `q` beyond `k`. -/
def hv {k : ℕ} (g : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) (q : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < n ∧ n ≤ k then min q (g (σ ⟨n - 1, by omega⟩)) else q

lemma card_rank_lt {k : ℕ} (σ : Equiv.Perm (Fin k)) (N : ℕ) :
    (Finset.univ.filter (fun j : Fin k => (σ.symm j).val < N)).card = min k N := by
  classical
  have : Finset.univ.filter (fun j : Fin k => (σ.symm j).val < N) =
      (Finset.univ.filter (fun m : Fin k => m.val < N)).map σ.toEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro h; exact ⟨σ.symm j, h, by simp⟩
    · rintro ⟨m, hm, rfl⟩; simpa using hm
  rw [this, Finset.card_map, Fin.card_filter_val_lt]

lemma per_scale {k : ℕ} (g : Fin k → ℝ) (q c : ℝ) (hc : 0 ≤ c)
    (dA : Finset (Fin k) → ℝ) (hdA : ∀ A, 0 ≤ dA A)
    (hev : ∀ (A : Finset (Fin k)) (i : Fin k) (R m : ℝ), i ∈ A → g i ≤ R → R < m →
        (∀ j ∈ A, j ≠ i → m ≤ g j) → c * (min q m - R) ≤ dA A)
    (s : ℕ) (hs : 2 ^ s ≤ k) :
    c / 8 * (hv g (Tuple.sort g) q (2 ^ (s + 1)) - hv g (Tuple.sort g) q (2 ^ s)) ≤
      ∑ A : Finset (Fin k), wt k ((1/2 : ℝ) ^ (s + 2)) A * dA A := by
  classical
  set σ := Tuple.sort g with hσ
  have hmono : Monotone (g ∘ σ) := Tuple.monotone_sort g
  set p : ℝ := (1/2 : ℝ) ^ (s + 2) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsum0 : 0 ≤ ∑ A : Finset (Fin k), wt k p A * dA A :=
    Finset.sum_nonneg (fun A _ => mul_nonneg (wt_nonneg k p hp0 hp1 A) (hdA A))
  set Δ := hv g σ q (2 ^ (s + 1)) - hv g σ q (2 ^ s) with hΔ
  by_cases hΔ0 : Δ ≤ 0
  · have : c / 8 * Δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hΔ0
    linarith
  push Not at hΔ0
  have h2s : 0 < 2 ^ s ∧ 2 ^ s ≤ k := ⟨by positivity, hs⟩
  set R := g (σ ⟨2 ^ s - 1, by omega⟩) with hR
  have hvs : hv g σ q (2 ^ s) = min q R := by unfold hv; rw [dif_pos h2s]
  have hvle : hv g σ q (2 ^ (s + 1)) ≤ q := by
    unfold hv; split_ifs
    · exact min_le_left _ _
    · exact le_refl _
  have hRlt : min q R < q := by rw [← hvs]; linarith
  have hminR : min q R = R := by
    rcases le_total q R with h | h
    · rw [min_eq_left h] at hRlt; exact absurd hRlt (lt_irrefl _)
    · exact min_eq_right h
  set m : ℝ := if h : 2 ^ (s + 1) ≤ k then g (σ ⟨2 ^ (s + 1) - 1, by
      have : 0 < 2 ^ (s + 1) := by positivity
      omega⟩) else q with hm
  have hvm : hv g σ q (2 ^ (s + 1)) = min q m := by
    unfold hv
    by_cases h : 2 ^ (s + 1) ≤ k
    · rw [dif_pos ⟨by positivity, h⟩, hm, dif_pos h]
    · rw [dif_neg (fun h' => h h'.2), hm, dif_neg h, min_self]
  have hΔeq : Δ = min q m - R := by rw [hΔ, hvm, hvs, hminR]
  set T1 := Finset.univ.filter (fun j : Fin k => (σ.symm j).val < 2 ^ s) with hT1
  set T := Finset.univ.filter (fun j : Fin k => (σ.symm j).val < 2 ^ (s + 1)) with hT
  have hT1T : T1 ⊆ T := by
    intro j hj
    simp only [hT1, hT, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have : 2 ^ s < 2 ^ (s + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  -- pointwise bound
  have hpt : ∀ A : Finset (Fin k),
      ∑ i ∈ T1, (if A ∩ T = {i} then c * Δ else 0) ≤ dA A := by
    intro A
    by_cases hex : ∃ i ∈ T1, A ∩ T = {i}
    · obtain ⟨i, hiT1, hAi⟩ := hex
      rw [Finset.sum_eq_single i]
      · rw [if_pos hAi]
        have hiA : i ∈ A := by
          have : i ∈ A ∩ T := by rw [hAi]; exact Finset.mem_singleton_self _
          exact (Finset.mem_inter.1 this).1
        have hgiR : g i ≤ R := by
          have hrk : (σ.symm i).val < 2 ^ s := by
            simpa [hT1] using hiT1
          have := hmono (show σ.symm i ≤ (⟨2 ^ s - 1, by omega⟩ : Fin k) from by
            rw [Fin.le_iff_val_le_val]; simp only; omega)
          simpa using this
        have hRm : R < m := by
          have h1 : R < min q m := by linarith [hΔeq, hΔ0]
          exact lt_of_lt_of_le h1 (min_le_right _ _)
        have hmj : ∀ j ∈ A, j ≠ i → m ≤ g j := by
          intro j hjA hji
          have hjT : j ∉ T := by
            intro hjT
            have : j ∈ A ∩ T := Finset.mem_inter.2 ⟨hjA, hjT⟩
            rw [hAi, Finset.mem_singleton] at this
            exact hji this
          have hrk : 2 ^ (s + 1) ≤ (σ.symm j).val := by
            simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjT
            exact hjT
          by_cases h : 2 ^ (s + 1) ≤ k
          · rw [hm, dif_pos h]
            have := hmono (show (⟨2 ^ (s + 1) - 1, by
                have : 0 < 2 ^ (s + 1) := by positivity
                omega⟩ : Fin k) ≤ σ.symm j from by
              rw [Fin.le_iff_val_le_val]; simp only; omega)
            simpa using this
          · exfalso; have := (σ.symm j).isLt; omega
        have := hev A i R m hiA hgiR hRm hmj
        rw [hΔeq]; exact this
      · intro i' hi' hne
        rw [if_neg]
        intro h'
        rw [hAi, Finset.singleton_inj] at h'
        exact hne h'.symm
      · intro h; exact absurd hiT1 h
    · rw [Finset.sum_eq_zero]
      · exact hdA A
      · intro i hi
        rw [if_neg]
        intro h; exact hex ⟨i, hi, h⟩
  -- summation
  have hstep : ∑ A : Finset (Fin k), wt k p A * dA A ≥
      ∑ i ∈ T1, (p * (1 - p) ^ (T.card - 1)) * (c * Δ) := by
    calc ∑ A : Finset (Fin k), wt k p A * dA A
        ≥ ∑ A : Finset (Fin k), wt k p A * ∑ i ∈ T1, (if A ∩ T = {i} then c * Δ else 0) :=
          Finset.sum_le_sum (fun A _ =>
            mul_le_mul_of_nonneg_left (hpt A) (wt_nonneg k p hp0 hp1 A))
      _ = ∑ i ∈ T1, ∑ A : Finset (Fin k), (if A ∩ T = {i} then wt k p A else 0) * (c * Δ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun A _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          split_ifs <;> ring
      _ = ∑ i ∈ T1, (p * (1 - p) ^ (T.card - 1)) * (c * Δ) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [← Finset.sum_mul, box k p T i (hT1T hi)]
  rw [Finset.sum_const, nsmul_eq_mul] at hstep
  have hcT1 : T1.card = 2 ^ s := by rw [hT1, card_rank_lt, min_eq_right hs]
  have hcT : T.card ≤ 2 ^ (s + 1) := by rw [hT, card_rank_lt]; exact min_le_right _ _
  have hpow : (1/2 : ℝ) ≤ (1 - p) ^ (T.card - 1) := by
    have h1 : (1 - p) ^ (2 ^ (s + 1)) ≤ (1 - p) ^ (T.card - 1) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    have h2 : 1 + ((2 ^ (s + 1) : ℕ) : ℝ) * (-p) ≤ (1 + -p) ^ (2 ^ (s + 1)) :=
      one_add_mul_le_pow (by linarith) _
    have h3 : ((2 ^ (s + 1) : ℕ) : ℝ) * p = 1 / 2 := by
      rw [hp]; push_cast
      rw [show (1/2:ℝ)^(s+2) = (1/2)^(s+1) * (1/2) by ring, ← mul_assoc, ← mul_pow]; norm_num
    have h4 : (1 + -p) = 1 - p := by ring
    rw [h4] at h2
    linarith
  have hT1p : ((T1.card : ℕ) : ℝ) * p = 1 / 4 := by
    rw [hcT1, hp]; push_cast
    rw [show (1/2:ℝ)^(s+2) = (1/2)^s * (1/4) by ring, ← mul_assoc, ← mul_pow]; norm_num
  have hcΔ : 0 ≤ c * Δ := mul_nonneg hc hΔ0.le
  have : c / 8 * Δ ≤ ((T1.card : ℕ) : ℝ) * (p * (1 - p) ^ (T.card - 1) * (c * Δ)) := by
    have e : ((T1.card : ℕ) : ℝ) * (p * (1 - p) ^ (T.card - 1) * (c * Δ)) =
        (((T1.card : ℕ) : ℝ) * p) * (1 - p) ^ (T.card - 1) * (c * Δ) := by ring
    rw [e, hT1p]
    nlinarith
  linarith

lemma comb_core {k : ℕ} (hk : 1 ≤ k) (g : Fin k → ℝ) (hg0 : ∀ i, 0 ≤ g i) (i0 : Fin k)
    (hgi0 : g i0 = 0) (q c : ℝ) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (dA : Finset (Fin k) → ℝ) (hdA : ∀ A, 0 ≤ dA A)
    (hev : ∀ (A : Finset (Fin k)) (i : Fin k) (R m : ℝ), i ∈ A → g i ≤ R → R < m →
        (∀ j ∈ A, j ≠ i → m ≤ g j) → c * (min q m - R) ≤ dA A) :
    c * q / 8 ≤ ∑ s ∈ Finset.range (Nat.log 2 k + 1),
      ∑ A : Finset (Fin k), wt k ((1/2 : ℝ) ^ (s + 2)) A * dA A := by
  set σ := Tuple.sort g
  have hmono : Monotone (g ∘ σ) := Tuple.monotone_sort g
  have hsc : ∀ s ∈ Finset.range (Nat.log 2 k + 1),
      c / 8 * (hv g σ q (2 ^ (s + 1)) - hv g σ q (2 ^ s)) ≤
        ∑ A : Finset (Fin k), wt k ((1/2 : ℝ) ^ (s + 2)) A * dA A := by
    intro s hs
    rw [Finset.mem_range] at hs
    have : 2 ^ s ≤ k := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_log_le_self 2 (by omega))
    exact per_scale g q c hc dA hdA hev s this
  refine le_trans ?_ (Finset.sum_le_sum hsc)
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun s => hv g σ q (2 ^ s))]
  have htop : hv g σ q (2 ^ (Nat.log 2 k + 1)) = q := by
    unfold hv
    rw [dif_neg]
    intro h
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
    omega
  have hbot : hv g σ q (2 ^ 0) = 0 := by
    unfold hv
    rw [dif_pos (by simp; omega)]
    have h1 : g (σ ⟨2 ^ 0 - 1, by simp; omega⟩) ≤ 0 := by
      have := hmono (show (⟨2 ^ 0 - 1, by simp; omega⟩ : Fin k) ≤ σ.symm i0 from by
        rw [Fin.le_iff_val_le_val]; simp)
      simp only [Function.comp, Equiv.apply_symm_apply] at this
      linarith
    have h2 := hg0 (σ ⟨2 ^ 0 - 1, by simp; omega⟩)
    rw [min_eq_right (by linarith)]
    linarith
  rw [htop, hbot]
  linarith

end COMB



open BourgainUnion.Euclidean

namespace COMB

instance sepH2 : TopologicalSpace.SeparableSpace H2 := by
  have hs : TopologicalSpace.IsSeparable (Set.range (fun n : ℕ => (lp.single 2 n (1:ℝ) : H2))) :=
    (Set.countable_range _).isSeparable
  have hcl := (hs.span (R := ℝ)).closure
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine hcl.mono ?_
  intro f _
  have hsum := lp.hasSum_single (p := 2) (E := fun _ : ℕ => ℝ) (by norm_num) f
  apply mem_closure_of_tendsto hsum
  filter_upwards with S
  apply Submodule.sum_mem
  intro n _
  have : lp.single 2 n (f n) = f n • (lp.single 2 n (1:ℝ) : H2) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- a linear isometry from a finite `ℓ²`-direct sum of copies of `H2` into `H2`. -/
def isoPi (ι : Type) [Fintype ι] : PiLp 2 (fun _ : ι => H2) →ₗᵢ[ℝ] H2 :=
  Classical.choice (HilbertEmbedding.exists_linearIsometry_l2 _)

lemma vor_lower (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ψ : H2 → ℝ → H2)
    (hψ : HyperplaneCollapse a b ψ) {X : Type*} [MetricSpace X] {k : ℕ}
    (U : Fin k → Set X) (D : ℝ) (hD : 1 ≤ D) (φ : Fin k → X → H2)
    (hφ : ∀ i, Terminal (U i) D (φ i)) (A : Finset (Fin k)) (hA : A.Nonempty)
    (x y : X) (i : Fin k) (hi : i ∈ A) (R m : ℝ)
    (hR : Metric.infDist x (U i) ≤ R) (hRm : R < m)
    (hm : ∀ j ∈ A, j ≠ i → m ≤ Metric.infDist x (U j)) :
    min 1 (a / 2) * (min (dist x y / (2 * D)) m - R) ≤
      dist (voronoiMap (fun j => U (A.orderEmbOfFin rfl j)) (fun j => φ (A.orderEmbOfFin rfl j)) ψ x)
        (voronoiMap (fun j => U (A.orderEmbOfFin rfl j)) (fun j => φ (A.orderEmbOfFin rfl j)) ψ y) := by
  classical
  set e := A.orderEmbOfFin rfl with he
  have hr : 1 ≤ A.card := Finset.card_pos.2 hA
  have h26 := (theorem_2_6 a b ha hb ψ hψ X A.card hr D hD (fun j => U (e j)) (fun j => φ (e j))
    (fun j => hφ (e j))).2
  have hiR : i ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨j0, hj0⟩ := hiR
  have hemem : ∀ j, e j ∈ A := fun j => Finset.orderEmbOfFin_mem A rfl j
  have hcell : x ∈ cell (fun j => U (e j)) j0 := by
    intro j hj
    simp only [radius]
    rw [hj0]
    have hne : e j ≠ i := by
      rw [← hj0]; intro h; exact hj (e.injective h)
    have := hm (e j) (hemem j) hne
    linarith
  have hgap : min (dist x y / (2 * D)) m - R ≤ gap (fun j => U (e j)) D j0 x y := by
    unfold gap
    have hrad : radius (fun j => U (e j)) j0 x = Metric.infDist x (U i) := by
      simp only [radius]; rw [hj0]
    rw [hrad]
    split_ifs with h1
    · have := min_le_left (dist x y / (2 * D)) m
      linarith
    · have hoth : m ≤ otherRadius (fun j => U (e j)) j0 x := by
        unfold otherRadius
        apply le_csInf
        · have : 2 ≤ A.card := by omega
          obtain ⟨j, hj⟩ : ∃ j : Fin A.card, j ≠ j0 := by
            by_cases h0 : j0.val = 0
            · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
            · exact ⟨⟨0, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
          exact ⟨_, j, hj, rfl⟩
        · rintro q ⟨j, hj, rfl⟩
          simp only [radius]
          have hne : e j ≠ i := by
            rw [← hj0]; intro h; exact hj (e.injective h)
          exact hm (e j) (hemem j) hne
      have := min_le_min_left (dist x y / (2 * D)) hoth
      linarith
  have hc : 0 ≤ min 1 (a / 2) := le_min (by norm_num) (by linarith)
  calc min 1 (a / 2) * (min (dist x y / (2 * D)) m - R)
      ≤ min 1 (a / 2) * gap (fun j => U (e j)) D j0 x y := mul_le_mul_of_nonneg_left hgap hc
    _ ≤ _ := h26 j0 x hcell y

lemma vor_upper (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ψ : H2 → ℝ → H2)
    (hψ : HyperplaneCollapse a b ψ) {X : Type*} [MetricSpace X] {k : ℕ}
    (U : Fin k → Set X) (D : ℝ) (hD : 1 ≤ D) (φ : Fin k → X → H2)
    (hφ : ∀ i, Terminal (U i) D (φ i)) (A : Finset (Fin k)) (hA : A.Nonempty) (x y : X) :
      dist (voronoiMap (fun j => U (A.orderEmbOfFin rfl j)) (fun j => φ (A.orderEmbOfFin rfl j)) ψ x)
        (voronoiMap (fun j => U (A.orderEmbOfFin rfl j)) (fun j => φ (A.orderEmbOfFin rfl j)) ψ y)
      ≤ max 1 (2 * Real.sqrt 2 * b) * dist x y := by
  have hr : 1 ≤ A.card := Finset.card_pos.2 hA
  exact (theorem_2_6 a b ha hb ψ hψ X A.card hr D hD _ _ (fun j => hφ _)).1 x (Set.mem_univ _)
    y (Set.mem_univ _)

lemma log_bound (k : ℕ) (hk : 1 ≤ k) : ((Nat.log 2 k : ℕ) : ℝ) + 1 ≤ 3 * Real.log ((k:ℝ) + 1) := by
  have h2 : (2:ℝ) ^ (Nat.log 2 k) ≤ (k:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl1 : ((Nat.log 2 k : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((k:ℝ) + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by linarith)
  have hl2 : Real.log 2 ≤ Real.log ((k:ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
  have hlog2 := Real.log_two_gt_d9
  have hn : (0:ℝ) ≤ (Nat.log 2 k : ℕ) := by positivity
  nlinarith

end COMB

open COMB in
theorem solution : ∃ C : ℝ, 1 ≤ C ∧ CombinationConstant C := by
  classical
  obtain ⟨a, b, ha, hb, ψ, hψ⟩ := Route.hyperplane_collapse
  set L := max 1 (2 * Real.sqrt 2 * b) with hL
  set c := min 1 (a / 2) with hc
  have hcpos : 0 < c := lt_min one_pos (by linarith)
  have hL1 : 1 ≤ L := le_max_left _ _
  refine ⟨max (48 * L / c) 2, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro X _ k hk U D hU hD hT
  choose φ hφ using hT
  set ℓ := Nat.log 2 k with hℓ
  let vor : Finset (Fin k) → X → H2 := fun A x =>
    if h : A.Nonempty then isoPi (Fin A.card)
      (voronoiMap (fun j => U (A.orderEmbOfFin rfl j)) (fun j => φ (A.orderEmbOfFin rfl j)) ψ x)
    else 0
  have hvor_up : ∀ A x y, dist (vor A x) (vor A y) ≤ L * dist x y := by
    intro A x y
    by_cases hA : A.Nonempty
    · simp only [vor, dif_pos hA, LinearIsometry.dist_map]
      exact vor_upper a b ha hb ψ hψ U D hD φ hφ A hA x y
    · simp only [vor, dif_neg hA, dist_self]
      exact mul_nonneg (by linarith) dist_nonneg
  have hvor_lo : ∀ (A : Finset (Fin k)) (x y : X) (i : Fin k) (R m : ℝ), i ∈ A →
      Metric.infDist x (U i) ≤ R → R < m → (∀ j ∈ A, j ≠ i → m ≤ Metric.infDist x (U j)) →
      c * (min (dist x y / (2 * D)) m - R) ≤ dist (vor A x) (vor A y) := by
    intro A x y i R m hi hR hRm hm
    have hA : A.Nonempty := ⟨i, hi⟩
    simp only [vor, dif_pos hA, LinearIsometry.dist_map]
    exact vor_lower a b ha hb ψ hψ U D hD φ hφ A hA x y i hi R m hR hRm hm
  let π : Fin (ℓ + 1) × Finset (Fin k) → ℝ :=
    fun pr => wt k ((1/2 : ℝ) ^ (pr.1.val + 2)) pr.2 / ((ℓ:ℝ) + 1)
  have hπ0 : ∀ pr, 0 ≤ π pr := fun pr =>
    div_nonneg (wt_nonneg k _ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) _)
      (by positivity)
  have hsplit : ∀ f : Fin (ℓ + 1) × Finset (Fin k) → ℝ,
      ∑ pr, f pr = ∑ s : Fin (ℓ + 1), ∑ A : Finset (Fin k), f (s, A) :=
    fun f => Fintype.sum_prod_type f
  have hπ1 : ∑ pr, π pr = 1 := by
    rw [hsplit]
    simp only [π, ← Finset.sum_div, sum_wt]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    field_simp
  let F0 : X → PiLp 2 (fun _ : Fin (ℓ + 1) × Finset (Fin k) => H2) :=
    fun x => WithLp.toLp 2 (fun pr => Real.sqrt (π pr) • vor pr.2 x)
  have hF0 : ∀ x y, dist (F0 x) (F0 y) =
      Real.sqrt (∑ pr, π pr * dist (vor pr.2 x) (vor pr.2 y) ^ 2) := by
    intro x y
    rw [PiLp.dist_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl (fun pr _ => ?_)
    simp only [F0]
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hπ0 pr)]
  have hup : ∀ x y, dist (F0 x) (F0 y) ≤ L * dist x y := by
    intro x y
    rw [hF0]
    have hLd : 0 ≤ L * dist x y := mul_nonneg (by linarith) dist_nonneg
    rw [Real.sqrt_le_left hLd]
    calc ∑ pr, π pr * dist (vor pr.2 x) (vor pr.2 y) ^ 2
        ≤ ∑ pr, π pr * (L * dist x y) ^ 2 := by
          refine Finset.sum_le_sum (fun pr _ => mul_le_mul_of_nonneg_left ?_ (hπ0 pr))
          exact pow_le_pow_left₀ dist_nonneg (hvor_up _ _ _) 2
      _ = (L * dist x y) ^ 2 := by rw [← Finset.sum_mul, hπ1, one_mul]
  have hlo : ∀ x y, c * dist x y / (16 * D * ((ℓ:ℝ) + 1)) ≤ dist (F0 x) (F0 y) := by
    intro x y
    obtain ⟨i0, hi0⟩ := hU x
    have hcore := comb_core hk (fun i => Metric.infDist x (U i))
      (fun i => Metric.infDist_nonneg) i0 (Metric.infDist_zero_of_mem hi0)
      (dist x y / (2 * D)) c (by positivity) hcpos.le
      (fun A => dist (vor A x) (vor A y)) (fun A => dist_nonneg)
      (fun A i R m hi hR hRm hm => hvor_lo A x y i R m hi hR hRm hm)
    have hsum : ∑ pr, π pr * dist (vor pr.2 x) (vor pr.2 y) =
        (∑ s ∈ Finset.range (ℓ + 1), ∑ A : Finset (Fin k),
          wt k ((1/2 : ℝ) ^ (s + 2)) A * dist (vor A x) (vor A y)) / ((ℓ:ℝ) + 1) := by
      rw [hsplit, ← Fin.sum_univ_eq_sum_range
        (fun s => ∑ A : Finset (Fin k), wt k ((1/2 : ℝ) ^ (s + 2)) A * dist (vor A x) (vor A y)),
        Finset.sum_div]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      simp only [π]; ring
    have hCS : (∑ pr, π pr * dist (vor pr.2 x) (vor pr.2 y)) ≤ dist (F0 x) (F0 y) := by
      rw [hF0]
      apply Real.le_sqrt_of_sq_le
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun pr => Real.sqrt (π pr))
        (fun pr => Real.sqrt (π pr) * dist (vor pr.2 x) (vor pr.2 y))
      have e1 : ∀ pr, Real.sqrt (π pr) * (Real.sqrt (π pr) * dist (vor pr.2 x) (vor pr.2 y)) =
          π pr * dist (vor pr.2 x) (vor pr.2 y) := by
        intro pr; rw [← mul_assoc, Real.mul_self_sqrt (hπ0 pr)]
      have e2 : ∀ pr, Real.sqrt (π pr) ^ 2 = π pr := fun pr => Real.sq_sqrt (hπ0 pr)
      have e3 : ∀ pr, (Real.sqrt (π pr) * dist (vor pr.2 x) (vor pr.2 y)) ^ 2 =
          π pr * dist (vor pr.2 x) (vor pr.2 y) ^ 2 := by
        intro pr; rw [mul_pow, e2]
      simp only [e1, e2, e3, hπ1, one_mul] at this
      exact this
    have hℓpos : (0:ℝ) < (ℓ:ℝ) + 1 := by positivity
    have : c * dist x y / (16 * D * ((ℓ:ℝ) + 1)) =
        c * (dist x y / (2 * D)) / 8 / ((ℓ:ℝ) + 1) := by
      field_simp; ring
    rw [this]
    calc c * (dist x y / (2 * D)) / 8 / ((ℓ:ℝ) + 1)
        ≤ (∑ s ∈ Finset.range (ℓ + 1), ∑ A : Finset (Fin k),
          wt k ((1/2 : ℝ) ^ (s + 2)) A * dist (vor A x) (vor A y)) / ((ℓ:ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith [hcore]) hℓpos.le
      _ = _ := hsum.symm
      _ ≤ _ := hCS
  -- normalize
  set κ : ℝ := 16 * D * ((ℓ:ℝ) + 1) / c with hκ
  have hκpos : 0 < κ := by positivity
  let G : X → H2 := fun x => κ • isoPi (Fin (ℓ + 1) × Finset (Fin k)) (F0 x)
  have hG : ∀ x y, dist (G x) (G y) = κ * dist (F0 x) (F0 y) := by
    intro x y
    simp only [G]
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hκpos, LinearIsometry.dist_map]
  refine ⟨max (κ * L) 1, ?_, G, le_max_right _ _, fun x y => ⟨?_, ?_⟩⟩
  · apply max_le
    · have hlb := log_bound k hk
      have : κ * L = 16 * L / c * D * ((ℓ:ℝ) + 1) := by rw [hκ]; ring
      rw [this]
      have h48 : 16 * L / c * D * ((ℓ:ℝ) + 1) ≤ 16 * L / c * D * (3 * Real.log ((k:ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left hlb; positivity
      have h2 : 16 * L / c * D * (3 * Real.log ((k:ℝ) + 1)) =
          48 * L / c * D * Real.log ((k:ℝ) + 1) := by ring
      have hlogpos : 0 ≤ Real.log ((k:ℝ) + 1) := Real.log_nonneg (by
        have : (0:ℝ) ≤ k := by positivity
        linarith)
      have h3 : 48 * L / c * D * Real.log ((k:ℝ) + 1) ≤
          max (48 * L / c) 2 * D * Real.log ((k:ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_right _ hlogpos
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      linarith
    · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hl2 : Real.log 2 ≤ Real.log ((k:ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
      have hlog2 := Real.log_two_gt_d9
      have h3 : 2 * D * Real.log ((k:ℝ) + 1) ≤ max (48 * L / c) 2 * D * Real.log ((k:ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      nlinarith
  · rw [hG]
    have := hlo x y
    have e : κ * (c * dist x y / (16 * D * ((ℓ:ℝ) + 1))) = dist x y := by
      rw [hκ]; field_simp
    have hκ' := mul_le_mul_of_nonneg_left this hκpos.le
    linarith
  · rw [hG]
    have h1 := mul_le_mul_of_nonneg_left (hup x y) hκpos.le
    have h2 : κ * (L * dist x y) ≤ max (κ * L) 1 * dist x y := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    linarith
