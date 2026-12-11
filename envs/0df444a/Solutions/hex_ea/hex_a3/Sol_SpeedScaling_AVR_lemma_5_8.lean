-- Prove2me | solution 1 for SpeedScaling.AVR.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:14:33.638671+00:00
-- url     : https://prove2.me/submissions/937c6de5-c526-4e92-9737-74c082509494

import Definitions.hex_05.hex_8d.Def_SpeedScaling_AVR_TreeInduced
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators Matrix

set_option autoImplicit false

private theorem gram_entry_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ M i j) (hcol : ∀ j, ∑ i, M i j = 1)
    (hordered : ∀ i j, j < i → M i j = 0)
    (hnest : ∀ i j k, i ≤ j → j ≤ k → M i j * M i k ≤ M i j * M j k)
    (j k : Fin n) : ∑ i, M i j * M i k ≤ M j k + M k j := by
  -- For ordered columns, sum the nesting inequality and use the column sum.
  have ordered (a b : Fin n) (hab : a ≤ b) : ∑ i, M i a * M i b ≤ M a b := by
    calc
      (∑ i, M i a * M i b) ≤ ∑ i, M i a * M a b := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hia : i ≤ a
        · exact hnest i a b hia hab
        · rw [hordered i a (lt_of_not_ge hia), zero_mul, zero_mul]
      _ = M a b := by rw [← Finset.sum_mul, hcol, one_mul]
  rcases le_total j k with hjk | hkj
  · exact (ordered j k hjk).trans (le_add_of_nonneg_right (hnonneg k j))
  · have h := ordered k j hkj
    simp_rw [mul_comm (M _ k)] at h
    exact h.trans (le_add_of_nonneg_left (hnonneg j k))

private theorem rayleigh_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ M i j)
    (hgram : ∀ j k, ∑ i, M i j * M i k ≤ M j k + M k j)
    (v : Fin n → ℝ) : v ⬝ᵥ (M *ᵥ v) ≤ 2 * (v ⬝ᵥ v) := by
  let u : Fin n → ℝ := fun i => |v i|
  let w := M *ᵥ u
  have hsign : v ⬝ᵥ (M *ᵥ v) ≤ u ⬝ᵥ w := by
    simp only [w, dot_mulVec_eq_sum_sum]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro i _
    dsimp [u]
    calc
      _ ≤ |v i * M i j * v j| := le_abs_self _
      _ = _ := by simp [abs_mul, abs_of_nonneg (hnonneg i j)]
  have hu_sq : u ⬝ᵥ u = v ⬝ᵥ v := by simp [u, dotProduct, ← sq, sq_abs]
  -- Expand the square of the matrix-vector product and contract the row sum.
  have hsquares : (∑ i, w i ^ 2) ≤ 2 * (u ⬝ᵥ w) := by
    calc
      (∑ i, w i ^ 2) = ∑ j, ∑ k, (∑ i, M i j * M i k) * (u j * u k) := by
        simp only [w, mulVec, dotProduct, pow_two, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => by ring))
      _ ≤ ∑ j, ∑ k, (M j k + M k j) * (u j * u k) := by
        exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (hgram j k) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = 2 * (u ⬝ᵥ w) := by
        simp only [add_mul, Finset.sum_add_distrib]
        have q : (∑ j, ∑ k, M j k * (u j * u k)) = u ⬝ᵥ w := by
          simp only [w, dotProduct, mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
        have qt : (∑ j, ∑ k, M k j * (u j * u k)) = u ⬝ᵥ w := by
          rw [Finset.sum_comm, ← q]
          exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
        rw [q, qt, two_mul]
  have hv₂ : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Combine the contraction estimate with Cauchy–Schwarz.
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  change (u ⬝ᵥ w) ^ 2 ≤ (∑ i, u i ^ 2) * ∑ i, w i ^ 2 at hcs
  have hmul := hcs.trans (mul_le_mul_of_nonneg_left hsquares hv₂)
  have hbound : u ⬝ᵥ w ≤ 2 * (u ⬝ᵥ u) := by
    change _ ≤ 2 * ∑ i, u i * u i
    simp only [← sq]
    by_contra! hc
    have hp : 0 < u ⬝ᵥ w := lt_of_le_of_lt (by positivity) hc
    nlinarith [mul_pos hp (sub_pos.mpr hc)]
  exact hsign.trans (hu_sq ▸ hbound)

private theorem eigenvalues_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hH : ((1 / 2 : ℝ) • (M + M.transpose)).IsHermitian)
    (hnonneg : ∀ i j, 0 ≤ M i j) (hcol : ∀ j, ∑ i, M i j = 1)
    (hordered : ∀ i j, j < i → M i j = 0)
    (hnest : ∀ i j k, i ≤ j → j ≤ k → M i j * M i k ≤ M i j * M j k)
    (i : Fin n) : hH.eigenvalues i ≤ 2 := by
  let v : Fin n → ℝ := ⇑(hH.eigenvectorBasis i)
  have hq : v ⬝ᵥ (((1 / 2 : ℝ) • (M + M.transpose)) *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
    rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, dotProduct_transpose_mulVec]
    simp only [smul_eq_mul]
    ring
  have hb := rayleigh_le M hnonneg (gram_entry_le M hnonneg hcol hordered hnest) v
  rw [← hq, hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul] at hb
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  have hp : 0 < v ⬝ᵥ v := by
    classical
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    simpa only [dotProduct, ← sq] using Finset.sum_pos' (fun k (_ : k ∈ Finset.univ) =>
      sq_nonneg (v k)) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  exact le_of_mul_le_mul_right hb hp

open Set MeasureTheory SpeedScaling.AVR
open scoped Classical

private theorem interval_column {n : ℕ} (l r : Fin n → ℝ)
    (hpos : ∀ j, l j < r j)
    (hnested : ∀ i j, i < j → (Ioo (l i) (r i) ∩ Ioo (l j) (r j)).Nonempty →
      Icc (l i) (r i) ⊆ Icc (l j) (r j))
    (hunit : ∀ j, volume (Icc (l j) (r j) \
        ⋃ i : Fin n, if i < j then Icc (l i) (r i) else ∅) = 1)
    (j : Fin n) :
    (∑ i : Fin n, if i ≤ j ∧ Icc (l i) (r i) ⊆ Icc (l j) (r j)
      then 1 / (r j - l j) else 0) = 1 := by
  classical
  let I (i : Fin n) := Ioo (l i) (r i)
  let C (i : Fin n) := Icc (l i) (r i)
  let D (i : Fin n) := I i \ ⋃ k : Fin n, if k < i then I k else ∅
  let s := Finset.univ.filter (fun i : Fin n => i ≤ j ∧ C i ⊆ C j)
  have hD (i : Fin n) : volume (D i) = 1 := by
    rw [← hunit i]
    apply measure_congr
    refine ae_eq_set_sdiff (Ioo_ae_eq_Icc (μ := volume)) ?_
    apply Filter.EventuallyEq.countable_iUnion
    intro k
    by_cases hki : k < i
    · simpa [hki, I, C] using (Ioo_ae_eq_Icc (μ := volume) (a := l k) (b := r k))
    · simp [hki]
  have hDm (i : Fin n) : MeasurableSet (D i) := by
    refine measurableSet_Ioo.diff (MeasurableSet.iUnion fun k => ?_)
    split_ifs
    · exact measurableSet_Ioo
    · exact MeasurableSet.empty
  have hbefore (i k : Fin n) (hik : i < k) : Disjoint (D i) (D k) := by
    apply Set.disjoint_left.mpr
    intro x hxi hxk
    exact hxk.2 (mem_iUnion.mpr ⟨i, by simpa [hik] using hxi.1⟩)
  have hd : Set.PairwiseDisjoint (↑s : Set (Fin n)) D := by
    intro i _ k _ hik
    rcases lt_or_gt_of_ne hik with h | h
    · exact hbefore i k h
    · exact (hbefore k i h).symm
  have hinside {i k : Fin n} (hik : C i ⊆ C k) : I i ⊆ I k := by
    have h := (Icc_subset_Icc_iff (hpos i).le).mp hik
    exact Ioo_subset_Ioo h.1 h.2
  -- A point belongs to the remainder of the first interval whose interior contains it.
  have hcover : (⋃ i ∈ s, D i) = I j := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, his, hxi⟩
      exact hinside (Finset.mem_filter.mp his).2.2 hxi.1
    · intro hx
      let t := Finset.univ.filter (fun i : Fin n => x ∈ I i)
      have hjt : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx⟩
      have ht : t.Nonempty := ⟨j, hjt⟩
      let i := t.min' ht
      have hxi : x ∈ I i := (Finset.mem_filter.mp (Finset.min'_mem t ht)).2
      have hle : i ≤ j := t.min'_le j hjt
      have hsub : C i ⊆ C j := by
        rcases lt_or_eq_of_le hle with hij | rfl
        · exact hnested i j hij ⟨x, hxi, hx⟩
        · exact Subset.rfl
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle, hsub⟩, hxi, ?_⟩
      intro hxprev
      obtain ⟨k, hk⟩ := mem_iUnion.mp hxprev
      by_cases hki : k < i
      · have hkt : k ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by simpa [hki] using hk⟩
        exact (not_lt_of_ge (t.min'_le k hkt)) hki
      · simp [hki] at hk
  have hlength : (s.card : ℝ) = r j - l j := by
    have hmeasure := measure_biUnion_finset (μ := volume) hd (fun i _ => hDm i)
    rw [hcover] at hmeasure
    simp only [hD, Finset.sum_const, nsmul_one] at hmeasure
    have hreal := congrArg ENNReal.toReal hmeasure
    simpa [I, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (hpos j).le)] using hreal.symm
  rw [← Finset.sum_filter]
  change (∑ _i ∈ s, 1 / (r j - l j)) = 1
  rw [Finset.sum_const, nsmul_eq_mul, hlength, mul_one_div, div_self (sub_ne_zero.mpr (hpos j).ne')]

theorem solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsTreeInduced M)
    (hH : ((1 / 2 : ℝ) • (M + M.transpose)).IsHermitian) :
    ∀ i : Fin n, hH.eigenvalues i ≤ 2 := by
  classical
  obtain ⟨l, r, hpos, hnested, hunit, hm⟩ := hM
  have hnonneg : ∀ i j, 0 ≤ M i j := by
    intro i j
    rw [hm]
    split_ifs
    · exact one_div_nonneg.mpr (sub_nonneg.mpr (hpos j).le)
    · exact le_rfl
  apply eigenvalues_le M hH hnonneg
  · intro j
    simp_rw [hm]
    exact interval_column l r hpos hnested hunit j
  · intro i j hij
    rw [hm, if_neg (fun h => (not_le_of_gt hij) h.1)]
  · intro i j k hij hjk
    by_cases h₁ : Icc (l i) (r i) ⊆ Icc (l j) (r j)
    · by_cases h₂ : Icc (l i) (r i) ⊆ Icc (l k) (r k)
      · have h₃ : Icc (l j) (r j) ⊆ Icc (l k) (r k) := by
          rcases lt_or_eq_of_le hjk with hjk' | rfl
          · obtain ⟨x, hx⟩ := nonempty_Ioo.mpr (hpos i)
            have hj := (Icc_subset_Icc_iff (hpos i).le).mp h₁
            have hk := (Icc_subset_Icc_iff (hpos i).le).mp h₂
            exact hnested j k hjk' ⟨x, Ioo_subset_Ioo hj.1 hj.2 hx,
              Ioo_subset_Ioo hk.1 hk.2 hx⟩
          · exact Subset.rfl
        rw [hm i k, if_pos ⟨hij.trans hjk, h₂⟩, hm j k, if_pos ⟨hjk, h₃⟩]
      · rw [hm i k, if_neg (fun h => h₂ h.2), mul_zero]
        exact mul_nonneg (hnonneg i j) (hnonneg j k)
    · rw [hm i j, if_neg (fun h => h₁ h.2), zero_mul, zero_mul]
