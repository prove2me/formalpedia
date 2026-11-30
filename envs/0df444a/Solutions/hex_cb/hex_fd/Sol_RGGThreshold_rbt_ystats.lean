-- Prove2me | solution 1 for RGGThreshold.rbt_ystats
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:46:34.122369+00:00
-- url     : https://prove2.me/submissions/71422fac-1fa0-498f-a2ca-7bcbb2288585

import Mathlib

open MeasureTheory

namespace RBTYS

lemma ae_box {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (β : ℝ)
    (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ β) : ∀ᵐ y ∂(Measure.pi ν), ∀ i, |y i| ≤ β := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hb i)

lemma integrable_box {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (β : ℝ)
    (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ β) (F : (Fin m → ℝ) → ℝ) (hF : Continuous F) :
    Integrable F (Measure.pi ν) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin m => Set.Icc (-β) β) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound hF.aestronglyMeasurable C ?_
  filter_upwards [ae_box ν β hb] with y hy
  exact hC y (fun i _ => abs_le.mp (hy i))

lemma integrable_one {ν : Measure ℝ} [IsProbabilityMeasure ν] (β : ℝ) (hb : ∀ᵐ y ∂ν, |y| ≤ β)
    (F : ℝ → ℝ) (hF : Continuous F) : Integrable F ν := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -β) (b := β)).exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound hF.aestronglyMeasurable C ?_
  filter_upwards [hb] with y hy
  exact hC y (abs_le.mp hy)

/-- Integrating a product of a function of coordinate `k` and a function not depending on
coordinate `k` against a product measure factorises. -/
lemma int_indep {m : ℕ} (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (k : Fin m)
    (g : ℝ → ℝ) (F : (Fin m → ℝ) → ℝ) (hF : ∀ y x, F (Function.update y k x) = F y) :
    ∫ y, g (y k) * F y ∂(Measure.pi ν) = (∫ x, g x ∂(ν k)) * ∫ y, F y ∂(Measure.pi ν) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := k.pos; omega⟩
  have hmp := measurePreserving_piFinSuccAbove ν k
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) k with he
  have hsymm : ∀ p : ℝ × (Fin m' → ℝ), e.symm p = k.insertNth p.1 p.2 := by
    intro p
    simp [he, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have hcomp : ∀ G : (Fin (m' + 1) → ℝ) → ℝ, ∫ y, G y ∂(Measure.pi ν) =
      ∫ p, G (k.insertNth p.1 p.2) ∂((ν k).prod (Measure.pi fun j => ν (k.succAbove j))) := by
    intro G
    have := hmp.integral_comp' (fun p => G (e.symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at this
    simp only [hsymm] at this
    exact this
  have hFi : ∀ x z, F (k.insertNth x z) = F (k.insertNth 0 z) := by
    intro x z
    rw [← hF (k.insertNth x z) 0, Fin.update_insertNth]
  have e1 : (fun p : ℝ × (Fin m' → ℝ) => g ((k.insertNth p.1 p.2 : Fin (m' + 1) → ℝ) k) *
      F (k.insertNth p.1 p.2)) = fun p => g p.1 * F (k.insertNth 0 p.2) := by
    ext p
    rw [Fin.insertNth_apply_same, hFi]
  have e2 : (fun p : ℝ × (Fin m' → ℝ) => F (k.insertNth p.1 p.2)) =
      fun p => (fun _ : ℝ => (1 : ℝ)) p.1 * F (k.insertNth 0 p.2) := by
    ext p
    rw [hFi, one_mul]
  have p1 := integral_prod_mul (μ := ν k) (ν := Measure.pi fun j => ν (k.succAbove j)) g
    (fun z => F (k.insertNth 0 z))
  have p2 := integral_prod_mul (μ := ν k) (ν := Measure.pi fun j => ν (k.succAbove j))
    (fun _ : ℝ => (1 : ℝ)) (fun z => F (k.insertNth 0 z))
  rw [hcomp, hcomp (fun y => F y), e1, e2, p1, p2]
  simp

def Dd {m : ℕ} (e : Fin m → ℝ) (j : Fin m) (x : ℝ) : ℝ := x ^ 2 - e j

def Gg {m : ℕ} (S : Fin m → Fin m → ℝ) (e : Fin m → ℝ) (i : Fin m) (y : Fin m → ℝ) : ℝ :=
  ∑ j, S i j * e j + ∑ j, (if j < i then S i j else 0) * Dd e j (y j)

lemma Dd_cont1 {m : ℕ} (e : Fin m → ℝ) (j : Fin m) : Continuous (fun x => Dd e j x) := by
  simp only [Dd]; fun_prop

lemma Dd_cont {m : ℕ} (e : Fin m → ℝ) (j : Fin m) :
    Continuous (fun y : Fin m → ℝ => Dd e j (y j)) :=
  (Dd_cont1 e j).comp (continuous_apply j)

lemma Gg_cont {m : ℕ} (S : Fin m → Fin m → ℝ) (e : Fin m → ℝ) (i : Fin m) :
    Continuous (fun y => Gg S e i y) := by
  simp only [Gg]
  exact continuous_const.add (continuous_finsetSum _ fun j _ => continuous_const.mul (Dd_cont e j))

lemma Gg_upd {m : ℕ} (S : Fin m → Fin m → ℝ) (e : Fin m → ℝ) (i k : Fin m) (hik : i ≤ k)
    (y : Fin m → ℝ) (x : ℝ) : Gg S e i (Function.update y k x) = Gg S e i y := by
  simp only [Gg]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [Function.update_of_ne (ne_of_lt (lt_of_lt_of_le h hik))]
  · simp

lemma split_lt {m : ℕ} (F : Fin m → Fin m → ℝ) (hF : ∀ i, F i i = 0) :
    ∑ i, ∑ j, F i j = ∑ i, ∑ j, ((if j < i then F i j else 0) + (if i < j then F i j else 0)) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.mpr h.le]
  · subst h; simp [hF]
  · simp [h, not_lt.mpr h.le]

lemma ident {m : ℕ} (κ : Fin m → Fin m → ℝ) (hκ : ∀ i, κ i i = 0) (e y : Fin m → ℝ) :
    ∑ i, ∑ j, κ i j * y i ^ 2 * y j ^ 2 - ∑ i, ∑ j, κ i j * e i * e j =
      ∑ i, Dd e i (y i) * Gg (fun i j => κ i j + κ j i) e i y := by
  have hy : ∀ i, y i ^ 2 = e i + Dd e i (y i) := fun i => by simp [Dd]
  have h1 : ∑ i, ∑ j, κ i j * y i ^ 2 * y j ^ 2 - ∑ i, ∑ j, κ i j * e i * e j =
      ∑ i, ∑ j, κ i j * (e i * Dd e j (y j)) + ∑ i, ∑ j, κ i j * (Dd e i (y i) * e j) +
        ∑ i, ∑ j, κ i j * (Dd e i (y i) * Dd e j (y j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy i, hy j]; ring
  have h2 : ∑ i, Dd e i (y i) * Gg (fun i j => κ i j + κ j i) e i y =
      ∑ i, ∑ j, Dd e i (y i) * ((κ i j + κ j i) * e j) +
        ∑ i, ∑ j, (if j < i then κ i j * (Dd e i (y i) * Dd e j (y j)) +
          κ j i * (Dd e j (y j) * Dd e i (y i)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Gg]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hA : ∑ i, ∑ j, κ i j * (e i * Dd e j (y j)) + ∑ i, ∑ j, κ i j * (Dd e i (y i) * e j) =
      ∑ i, ∑ j, Dd e i (y i) * ((κ i j + κ j i) * e j) := by
    rw [Finset.sum_comm (f := fun i j => κ i j * (e i * Dd e j (y j))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hB : ∑ i, ∑ j, κ i j * (Dd e i (y i) * Dd e j (y j)) =
      ∑ i, ∑ j, (if j < i then κ i j * (Dd e i (y i) * Dd e j (y j)) +
          κ j i * (Dd e j (y j) * Dd e i (y i)) else 0) := by
    rw [split_lt (fun i j => κ i j * (Dd e i (y i) * Dd e j (y j))) (fun i => by simp [hκ])]
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => if i < j then κ i j * (Dd e i (y i) * Dd e j (y j)) else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [h1, h2, hA, hB]

theorem ystats_core (m : ℕ) (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (b : ℝ) (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ b) (κ : Fin m → Fin m → ℝ) (hκ : ∀ i, κ i i = 0)
    (e f4 : Fin m → ℝ) (he : ∀ i, ∫ x, x ^ 2 ∂(ν i) = e i) (hf : ∀ i, ∫ x, x ^ 4 ∂(ν i) = f4 i) :
    ∫ y, (∑ i, ∑ j, κ i j * y i ^ 2 * y j ^ 2) ∂(Measure.pi ν) =
        ∑ i, ∑ j, κ i j * e i * e j ∧
    ∫ y, (∑ i, ∑ j, κ i j * y i ^ 2 * y j ^ 2 - ∑ i, ∑ j, κ i j * e i * e j) ^ 2
        ∂(Measure.pi ν) ≤
      ∑ i, f4 i * (∑ j, (κ i j + κ j i) * e j) ^ 2 +
        ∑ i, ∑ j, (κ i j + κ j i) ^ 2 * f4 i * f4 j := by
  have hI : ∀ F : (Fin m → ℝ) → ℝ, Continuous F → Integrable F (Measure.pi ν) :=
    fun F hF => integrable_box ν b hb F hF
  have hI1 : ∀ i (g : ℝ → ℝ), Continuous g → Integrable g (ν i) :=
    fun i g hg => integrable_one b (hb i) g hg
  have hcoord : ∀ k (g : ℝ → ℝ), ∫ y, g (y k) ∂(Measure.pi ν) = ∫ x, g x ∂(ν k) := by
    intro k g
    have := int_indep ν k g (fun _ => 1) (fun _ _ => rfl)
    simpa using this
  have hpair : ∀ j k (g h : ℝ → ℝ), j ≠ k →
      ∫ y, g (y j) * h (y k) ∂(Measure.pi ν) = (∫ x, g x ∂(ν j)) * ∫ x, h x ∂(ν k) := by
    intro j k g h hjk
    rw [int_indep ν j g (fun y => h (y k)) (fun y x => by
      simp only [Function.update_of_ne (Ne.symm hjk)]), hcoord k h]
  have hDmean : ∀ i, ∫ x, Dd e i x ∂(ν i) = 0 := by
    intro i
    simp only [Dd]
    rw [integral_sub (hI1 i _ (by fun_prop)) (integrable_const _), he i]
    simp
  set v : Fin m → ℝ := fun i => ∫ x, Dd e i x ^ 2 ∂(ν i) with hv
  have hvb : ∀ i, 0 ≤ v i ∧ v i ≤ f4 i := by
    intro i
    refine ⟨integral_nonneg fun x => sq_nonneg _, ?_⟩
    show ∫ x, Dd e i x ^ 2 ∂(ν i) ≤ f4 i
    have h1 : Integrable (fun x : ℝ => x ^ 4) (ν i) := hI1 i _ (by fun_prop)
    have h2 : Integrable (fun x : ℝ => 2 * e i * x ^ 2) (ν i) := hI1 i _ (by fun_prop)
    have : (fun x => Dd e i x ^ 2) = fun x => (x ^ 4 - 2 * e i * x ^ 2) + e i ^ 2 := by
      ext x; simp only [Dd]; ring
    have h12 : Integrable (fun x : ℝ => x ^ 4 - 2 * e i * x ^ 2) (ν i) := h1.sub h2
    rw [this, integral_add h12 (integrable_const _), integral_sub h1 h2, integral_const_mul,
      he i, hf i]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg (e i)]
  have hDD : ∀ j l, ∫ y, Dd e j (y j) * Dd e l (y l) ∂(Measure.pi ν) = if j = l then v j else 0 := by
    intro j l
    by_cases h : j = l
    · subst h
      rw [if_pos rfl]
      have := hcoord j (fun x => Dd e j x ^ 2)
      rw [show v j = ∫ x, Dd e j x ^ 2 ∂(ν j) from rfl, ← this]
      congr 1; ext y; ring
    · rw [if_neg h, hpair j l _ _ h, hDmean j, zero_mul]
  -- mean
  have hmean : ∫ y, (∑ i, ∑ j, κ i j * y i ^ 2 * y j ^ 2) ∂(Measure.pi ν) =
      ∑ i, ∑ j, κ i j * e i * e j := by
    rw [integral_finsetSum _ (fun i _ => hI _ (continuous_finsetSum _ fun j _ => by fun_prop))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hI _ (by fun_prop))]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hκ]
    · have := hpair i j (fun x => x ^ 2) (fun x => x ^ 2) hij
      simp only [mul_assoc]
      rw [integral_const_mul, this, he i, he j]
  refine ⟨hmean, ?_⟩
  -- orthogonality of centred squares
  have horth : ∀ (a0 : ℝ) (c : Fin m → ℝ),
      ∫ y, (a0 + ∑ j, c j * Dd e j (y j)) ^ 2 ∂(Measure.pi ν) = a0 ^ 2 + ∑ j, c j ^ 2 * v j := by
    intro a0 c
    have e1 : ∀ y : Fin m → ℝ, (a0 + ∑ j, c j * Dd e j (y j)) ^ 2 =
        a0 ^ 2 + (∑ j, (2 * a0 * c j) * Dd e j (y j) +
          ∑ j, ∑ l, (c j * c l) * (Dd e j (y j) * Dd e l (y l))) := by
      intro y
      have h3 : (∑ j, c j * Dd e j (y j)) ^ 2 =
          ∑ j, ∑ l, (c j * c l) * (Dd e j (y j) * Dd e l (y l)) := by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      have h2 : 2 * a0 * ∑ j, c j * Dd e j (y j) = ∑ j, (2 * a0 * c j) * Dd e j (y j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [add_sq, h3, h2]; ring
    have i1 : Integrable (fun y : Fin m → ℝ => ∑ j, (2 * a0 * c j) * Dd e j (y j)) (Measure.pi ν) :=
      hI _ (continuous_finsetSum _ fun j _ => continuous_const.mul (Dd_cont e j))
    have i2 : Integrable (fun y : Fin m → ℝ =>
        ∑ j, ∑ l, (c j * c l) * (Dd e j (y j) * Dd e l (y l))) (Measure.pi ν) :=
      hI _ (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
        continuous_const.mul ((Dd_cont e j).mul (Dd_cont e l)))
    have i12 : Integrable (fun y : Fin m → ℝ => ∑ j, (2 * a0 * c j) * Dd e j (y j) +
        ∑ j, ∑ l, (c j * c l) * (Dd e j (y j) * Dd e l (y l))) (Measure.pi ν) := i1.add i2
    have k1 : ∀ j ∈ Finset.univ, Integrable (fun y : Fin m → ℝ => (2 * a0 * c j) * Dd e j (y j))
        (Measure.pi ν) := fun j _ => hI _ (continuous_const.mul (Dd_cont e j))
    have k2 : ∀ j ∈ Finset.univ, Integrable (fun y : Fin m → ℝ =>
        ∑ l, (c j * c l) * (Dd e j (y j) * Dd e l (y l))) (Measure.pi ν) :=
      fun j _ => hI _ (continuous_finsetSum _ fun l _ =>
        continuous_const.mul ((Dd_cont e j).mul (Dd_cont e l)))
    rw [integral_congr_ae (Filter.Eventually.of_forall e1), integral_add (integrable_const _) i12,
      integral_add i1 i2, integral_finsetSum _ k1, integral_finsetSum _ k2]
    have e2 : ∀ j, ∫ y, (2 * a0 * c j) * Dd e j (y j) ∂(Measure.pi ν) = 0 := by
      intro j
      rw [integral_const_mul, hcoord j (Dd e j), hDmean j, mul_zero]
    have e3 : ∀ j, ∫ y, ∑ l, (c j * c l) * (Dd e j (y j) * Dd e l (y l)) ∂(Measure.pi ν) =
        c j ^ 2 * v j := by
      intro j
      have k3 : ∀ l ∈ Finset.univ, Integrable (fun y : Fin m → ℝ =>
          (c j * c l) * (Dd e j (y j) * Dd e l (y l))) (Measure.pi ν) :=
        fun l _ => hI _ (continuous_const.mul ((Dd_cont e j).mul (Dd_cont e l)))
      rw [integral_finsetSum _ k3]
      simp_rw [integral_const_mul, hDD]
      simp [sq]
    simp only [e2, e3, Finset.sum_const_zero, zero_add, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  -- the martingale-difference decomposition
  set S : Fin m → Fin m → ℝ := fun i j => κ i j + κ j i with hS
  have hX : ∀ i, Continuous (fun y : Fin m → ℝ => Dd e i (y i) * Gg S e i y) :=
    fun i => (Dd_cont e i).mul (Gg_cont S e i)
  have hcross : ∀ i k, k ≠ i → ∫ y, (Dd e i (y i) * Gg S e i y) * (Dd e k (y k) * Gg S e k y)
      ∂(Measure.pi ν) = 0 := by
    intro i k hki
    rcases lt_or_gt_of_ne hki with h | h
    · have := int_indep ν i (Dd e i) (fun y => Dd e k (y k) * Gg S e k y * Gg S e i y)
        (fun y x => by
          simp only [Function.update_of_ne (ne_of_lt h), Gg_upd S e k i h.le, Gg_upd S e i i le_rfl])
      rw [hDmean i, zero_mul] at this
      rw [← this]
      congr 1; ext y; ring
    · have := int_indep ν k (Dd e k) (fun y => Dd e i (y i) * Gg S e i y * Gg S e k y)
        (fun y x => by
          simp only [Function.update_of_ne (ne_of_lt h), Gg_upd S e i k h.le, Gg_upd S e k k le_rfl])
      rw [hDmean k, zero_mul] at this
      rw [← this]
      congr 1; ext y; ring
  have hdiagi : ∀ i, ∫ y, (Dd e i (y i) * Gg S e i y) * (Dd e i (y i) * Gg S e i y)
      ∂(Measure.pi ν) = v i * ((∑ j, S i j * e j) ^ 2 + ∑ j, (if j < i then S i j else 0) ^ 2 * v j) := by
    intro i
    have := int_indep ν i (fun x => Dd e i x ^ 2) (fun y => Gg S e i y ^ 2)
      (fun y x => by simp only [Gg_upd S e i i le_rfl])
    have hG := horth (∑ j, S i j * e j) (fun j => if j < i then S i j else 0)
    simp only [Gg] at this
    rw [hG] at this
    rw [show v i = ∫ x, Dd e i x ^ 2 ∂(ν i) from rfl, ← this]
    congr 1; ext y; simp only [Gg]; ring
  have hsq : ∀ y : Fin m → ℝ, (∑ i, ∑ j, κ i j * y i ^ 2 * y j ^ 2 -
      ∑ i, ∑ j, κ i j * e i * e j) ^ 2 =
      ∑ i, ∑ k, (Dd e i (y i) * Gg S e i y) * (Dd e k (y k) * Gg S e k y) := by
    intro y
    rw [ident κ hκ e y, sq, Finset.sum_mul_sum]
  have k4 : ∀ i ∈ Finset.univ, Integrable (fun y : Fin m → ℝ =>
      ∑ k, (Dd e i (y i) * Gg S e i y) * (Dd e k (y k) * Gg S e k y)) (Measure.pi ν) :=
    fun i _ => hI _ (continuous_finsetSum _ fun k _ => (hX i).mul (hX k))
  rw [integral_congr_ae (Filter.Eventually.of_forall hsq), integral_finsetSum _ k4]
  have hrow : ∀ i, ∫ y, ∑ k, (Dd e i (y i) * Gg S e i y) * (Dd e k (y k) * Gg S e k y)
      ∂(Measure.pi ν) =
      v i * ((∑ j, S i j * e j) ^ 2 + ∑ j, (if j < i then S i j else 0) ^ 2 * v j) := by
    intro i
    have k5 : ∀ k ∈ Finset.univ, Integrable (fun y : Fin m → ℝ =>
        (Dd e i (y i) * Gg S e i y) * (Dd e k (y k) * Gg S e k y)) (Measure.pi ν) :=
      fun k _ => hI _ ((hX i).mul (hX k))
    rw [integral_finsetSum _ k5,
      Finset.sum_eq_single i (fun k _ hk => hcross i k hk) (fun h => absurd (Finset.mem_univ i) h),
      hdiagi i]
  simp only [hrow]
  have hf0 : ∀ i, 0 ≤ f4 i := fun i => le_trans (hvb i).1 (hvb i).2
  have t1 : ∀ i, v i * (∑ j, S i j * e j) ^ 2 ≤ f4 i * (∑ j, (κ i j + κ j i) * e j) ^ 2 :=
    fun i => mul_le_mul_of_nonneg_right (hvb i).2 (sq_nonneg _)
  have t2 : ∀ i j, v i * ((if j < i then S i j else 0) ^ 2 * v j) ≤
      (κ i j + κ j i) ^ 2 * f4 i * f4 j := by
    intro i j
    have hvv : v i * v j ≤ f4 i * f4 j :=
      mul_le_mul (hvb i).2 (hvb j).2 (hvb j).1 (hf0 i)
    split_ifs
    · have : 0 ≤ S i j ^ 2 := sq_nonneg _
      calc v i * (S i j ^ 2 * v j) = S i j ^ 2 * (v i * v j) := by ring
        _ ≤ S i j ^ 2 * (f4 i * f4 j) := mul_le_mul_of_nonneg_left hvv this
        _ = _ := by simp only [hS]; ring
    · have := mul_nonneg (hf0 i) (hf0 j)
      have h0 : (0 : ℝ) ≤ (κ i j + κ j i) ^ 2 * f4 i * f4 j := by
        rw [mul_assoc]; exact mul_nonneg (sq_nonneg _) this
      simpa using h0
  calc ∑ i, v i * ((∑ j, S i j * e j) ^ 2 + ∑ j, (if j < i then S i j else 0) ^ 2 * v j)
      = ∑ i, v i * (∑ j, S i j * e j) ^ 2 +
          ∑ i, ∑ j, v i * ((if j < i then S i j else 0) ^ 2 * v j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_add, Finset.mul_sum]
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun i _ => t1 i)
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => t2 i j)

end RBTYS

open RBTYS in
theorem solution (m : ℕ) (ν : Fin m → Measure ℝ) (hν : ∀ i, IsProbabilityMeasure (ν i))
    (b : ℝ) (hb : ∀ i, ∀ᵐ y ∂(ν i), |y| ≤ b) (κ : Fin m → Fin m → ℝ) (hκ : ∀ i, κ i i = 0) :
    ∫ y, (∑ i, ∑ j, κ i j * y i ^ 2 * y j ^ 2) ∂(Measure.pi ν) =
        ∑ i, ∑ j, κ i j * (∫ y, y ^ 2 ∂(ν i)) * (∫ y, y ^ 2 ∂(ν j)) ∧
    ∫ y, (∑ i, ∑ j, κ i j * y i ^ 2 * y j ^ 2 -
        ∑ i, ∑ j, κ i j * (∫ y, y ^ 2 ∂(ν i)) * (∫ y, y ^ 2 ∂(ν j))) ^ 2 ∂(Measure.pi ν) ≤
      ∑ i, (∫ y, y ^ 4 ∂(ν i)) * (∑ j, (κ i j + κ j i) * ∫ y, y ^ 2 ∂(ν j)) ^ 2 +
        ∑ i, ∑ j, (κ i j + κ j i) ^ 2 * (∫ y, y ^ 4 ∂(ν i)) * (∫ y, y ^ 4 ∂(ν j)) := by
  haveI := hν
  exact ystats_core m ν b hb κ hκ (fun i => ∫ y, y ^ 2 ∂(ν i)) (fun i => ∫ y, y ^ 4 ∂(ν i))
    (fun _ => rfl) (fun _ => rfl)
