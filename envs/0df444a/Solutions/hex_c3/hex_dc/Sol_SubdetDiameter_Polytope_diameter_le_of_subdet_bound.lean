-- Prove2me | solution 1 for SubdetDiameter.Polytope.diameter_le_of_subdet_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:37:36.784383+00:00
-- url     : https://prove2.me/submissions/5bfd0f80-7970-40a6-b6c3-d0564f7ae8bc

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
import Theorems.hex_8d.hex_1e.Thm_SubdetDiameter_Gauss_vertices_finite
import Theorems.hex_cc.hex_45.Thm_SubdetDiameter_Gauss_inradius
import Theorems.hex_34.hex_0c.Thm_SubdetDiameter_Gauss_gaussian_normalCone_lower
import Theorems.hex_e4.hex_61.Thm_SubdetDiameter_Gauss_gaussian_biUnion_normalCone
import Theorems.hex_80.hex_8b.Thm_SubdetDiameter_Gauss_volume_expansion
import Theorems.hex_8b.hex_a3.Thm_SubdetDiameter_Gauss_numeric_bound
import Theorems.hex_50.hex_57.Thm_SubdetDiameter_Gauss_adj_mem_extremePoints
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
open SubdetDiameter.Polytope
namespace SubdetDiameter.Gauss.MainAux
theorem adj_symm {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {u v : E}
    (h : Hirsch.Adj P u v) : Hirsch.Adj P v u :=
  ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩
theorem layer_zero {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    layer P v 0 = {v} := by
  ext u
  constructor
  · rintro ⟨w, h0, h1, -⟩
    rw [Set.mem_singleton_iff, ← h1, h0]
  · intro hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨fun _ => u, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
theorem layer_mono_succ {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) (j : ℕ) : layer P v j ⊆ layer P v (j + 1) := by
  rintro u ⟨w, h0, hj, hstep⟩
  refine ⟨fun i => w (min i j), ?_, ?_, ?_⟩
  · simp only [Nat.zero_min]; exact h0
  · simp only [show min (j + 1) j = j from min_eq_right (Nat.le_succ j)]; exact hj
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · have h1 : min i j = i := min_eq_left h.le
      have h2 : min (i + 1) j = i + 1 := min_eq_left h
      simp only [h1, h2]
      exact hstep i h
    · subst h
      left
      simp only [min_self, show min (i + 1) i = i from min_eq_right (Nat.le_succ i)]
theorem nbhd_layer_sub {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    nbhd P (layer P v j) ⊆ layer P v (j + 1) := by
  rintro u ⟨-, -, x, ⟨w, h0, hj, hstep⟩, hadj⟩
  refine ⟨fun i => if i ≤ j then w i else u, ?_, ?_, ?_⟩
  · simp only [Nat.zero_le, if_true]; exact h0
  · simp only [show ¬ (j + 1 ≤ j) by omega, if_false]
  · intro i hi
    by_cases h : i < j
    · have h1 : i ≤ j := h.le
      have h2 : i + 1 ≤ j := h
      simp only [h1, h2, if_true]
      exact hstep i h
    · have hij : i = j := by omega
      subst hij
      right
      simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false]
      rw [hj]
      exact adj_symm hadj
theorem layer_sub {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n))
    (hv : v ∈ Set.extremePoints ℝ P) (j : ℕ) : layer P v j ⊆ Set.extremePoints ℝ P := by
  rintro u ⟨w, h0, hj, hstep⟩
  have key : ∀ i, i ≤ j → w i ∈ Set.extremePoints ℝ P := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; exact hv
    | succ k ih =>
      intro hk
      rcases hstep k (by omega) with h | h
      · rw [← h]; exact ih (by omega)
      · exact (SubdetDiameter.Gauss.adj_mem_extremePoints P _ _ h).2
  rw [← hj]
  exact key j le_rfl
theorem union_eq_sum {n : ℕ} (P S : Set (EuclideanSpace ℝ (Fin n))) (hS : S.Finite)
    (hSP : S ⊆ P) :
    stdGaussian (EuclideanSpace ℝ (Fin n))
        (⋃ v ∈ S, FirstOrderOpt.ConvexTheory.normalCone P v) =
      ∑ v ∈ hS.toFinset, stdGaussian (EuclideanSpace ℝ (Fin n))
        (FirstOrderOpt.ConvexTheory.normalCone P v) := by
  rw [← SubdetDiameter.Gauss.gaussian_biUnion_normalCone P hS.toFinset (by simpa using hSP)]
  congr 1
  ext x
  simp
theorem union_add {n : ℕ} (P S T : Set (EuclideanSpace ℝ (Fin n))) (hS : S.Finite)
    (hT : T.Finite) (hSP : S ⊆ P) (hTP : T ⊆ P) (hd : Disjoint S T) :
    stdGaussian (EuclideanSpace ℝ (Fin n))
        (⋃ v ∈ S ∪ T, FirstOrderOpt.ConvexTheory.normalCone P v) =
      stdGaussian (EuclideanSpace ℝ (Fin n))
          (⋃ v ∈ S, FirstOrderOpt.ConvexTheory.normalCone P v) +
        stdGaussian (EuclideanSpace ℝ (Fin n))
          (⋃ v ∈ T, FirstOrderOpt.ConvexTheory.normalCone P v) := by
  rw [union_eq_sum P (S ∪ T) (hS.union hT) (Set.union_subset hSP hTP), union_eq_sum P S hS hSP,
    union_eq_sum P T hT hTP, ← Finset.sum_union (Set.Finite.disjoint_toFinset.2 hd)]
  congr 1
  ext x
  simp
end SubdetDiameter.Gauss.MainAux
open SubdetDiameter.Gauss.MainAux in
theorem solution (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℝ) (Δ : ℕ) (hΔ : SubdetBound A Δ)
    (hbdd : Bornology.IsBounded (Hirsch.Hpoly (rowVec A) b)) :
    Hirsch.DiamLE (Hirsch.Hpoly (rowVec A) b)
      (2 * ⌊Real.sqrt (2 * Real.pi) * (Δ : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 2) *
          Real.log (2 ^ n * (n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2) * (Δ : ℝ) ^ n)⌋₊
        + 2) := by
  set P := Hirsch.Hpoly (rowVec A) b with hP
  set K := Real.sqrt (2 * Real.pi) * (Δ : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 2) *
          Real.log (2 ^ n * (n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2) * (Δ : ℝ) ^ n) with hK
  intro u hu v hv
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    have huv : u = v := by
      ext i
      exact i.elim0
    exact ⟨fun _ => u, rfl, huv, fun i _ => Or.inl rfl⟩
  have hΔ1 : 1 ≤ Δ := (SubdetDiameter.Gauss.inradius A b Δ hΔ hn u hu).1
  have hVfin := SubdetDiameter.Gauss.vertices_finite A b
  set M : Set (EuclideanSpace ℝ (Fin n)) → ℝ := fun S =>
    (stdGaussian (EuclideanSpace ℝ (Fin n))
      (⋃ v ∈ S, FirstOrderOpt.ConvexTheory.normalCone P v)).toReal with hM
  set α := Real.sqrt (2 / Real.pi) / ((Δ : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 2)) with hα
  set β := 1 / (Real.sqrt (2 * Real.pi * Real.exp 1) ^ n * ((n : ℝ) * Δ) ^ n) with hβ
  set J := ⌊K⌋₊ + 1 with hJ
  have hβpos : 0 < β := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
    positivity
  have hαpos : 0 ≤ α := by positivity
  have hnum : 1 / 2 < (1 + α) ^ J * β := SubdetDiameter.Gauss.numeric_bound n Δ hn hΔ1
  have key : ∀ x ∈ Set.extremePoints ℝ P, 1 / 2 < M (layer P x J) := by
    intro x hx
    have hsub : ∀ j, layer P x j ⊆ Set.extremePoints ℝ P := layer_sub P x hx
    have hfin : ∀ j, (layer P x j).Finite := fun j => hVfin.subset (hsub j)
    have h0 : β ≤ M (layer P x 0) := by
      have hlow := SubdetDiameter.Gauss.gaussian_normalCone_lower A b Δ hΔ hn x hx
      have heq : M (layer P x 0) = (stdGaussian (EuclideanSpace ℝ (Fin n))
          (FirstOrderOpt.ConvexTheory.normalCone P x)).toReal := by
        simp only [hM, layer_zero, Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left]
      rw [heq, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      exact hlow
    have hmono : ∀ j, M (layer P x j) ≤ M (layer P x (j + 1)) := by
      intro j
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      exact Set.biUnion_subset_biUnion_left (layer_mono_succ P x j)
    have hgrow : ∀ j, M (layer P x j) ≤ 1 / 2 → 0 < M (layer P x j) →
        (1 + α) * M (layer P x j) ≤ M (layer P x (j + 1)) := by
      intro j hhalf hpos
      have hexp : α * M (layer P x j) ≤ M (nbhd P (layer P x j)) :=
        SubdetDiameter.Gauss.volume_expansion A b Δ hΔ hbdd hn (layer P x j) (hsub j) hpos hhalf
      have hN : nbhd P (layer P x j) ⊆ Set.extremePoints ℝ P := fun y hy => hy.1
      have hdisj : Disjoint (layer P x j) (nbhd P (layer P x j)) :=
        Set.disjoint_left.2 fun y hy hy' => hy'.2.1 hy
      have hadd := union_add P _ _ (hfin j) (hVfin.subset hN)
        ((hsub j).trans (extremePoints_subset)) (hN.trans (extremePoints_subset)) hdisj
      have hle : M (layer P x j ∪ nbhd P (layer P x j)) ≤ M (layer P x (j + 1)) := by
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        apply measure_mono
        exact Set.biUnion_subset_biUnion_left
          (Set.union_subset (layer_mono_succ P x j) (nbhd_layer_sub P x j))
      have hsum : M (layer P x j ∪ nbhd P (layer P x j)) =
          M (layer P x j) + M (nbhd P (layer P x j)) := by
        simp only [hM]
        rw [hadd, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      nlinarith
    have hind : ∀ j, M (layer P x j) ≤ 1 / 2 → (1 + α) ^ j * β ≤ M (layer P x j) := by
      intro j
      induction j with
      | zero => intro _; simpa using h0
      | succ k ih =>
        intro hk
        have hk' : M (layer P x k) ≤ 1 / 2 := (hmono k).trans hk
        have hih := ih hk'
        have hpos : 0 < M (layer P x k) := lt_of_lt_of_le (by positivity) hih
        have hg := hgrow k hk' hpos
        calc (1 + α) ^ (k + 1) * β = (1 + α) * ((1 + α) ^ k * β) := by ring
          _ ≤ (1 + α) * M (layer P x k) := by gcongr
          _ ≤ _ := hg
    by_contra hcon
    have hcon' : M (layer P x J) ≤ 1 / 2 := not_lt.1 hcon
    have := hind J hcon'
    linarith
  obtain ⟨a, haU, haV⟩ : ∃ a, a ∈ layer P u J ∧ a ∈ layer P v J := by
    by_contra hcon
    have hdisj : Disjoint (layer P u J) (layer P v J) :=
      Set.disjoint_left.2 fun y hy hy' => hcon ⟨y, hy, hy'⟩
    have hsu := layer_sub P u hu J
    have hsv := layer_sub P v hv J
    have hadd := union_add P _ _ (hVfin.subset hsu) (hVfin.subset hsv)
      (hsu.trans extremePoints_subset) (hsv.trans extremePoints_subset) hdisj
    have h1 : stdGaussian (EuclideanSpace ℝ (Fin n))
        (⋃ y ∈ layer P u J ∪ layer P v J, FirstOrderOpt.ConvexTheory.normalCone P y) ≤ 1 :=
      prob_le_one
    have hsum : M (layer P u J) + M (layer P v J) ≤ 1 := by
      simp only [hM]
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← hadd]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    have := key u hu
    have := key v hv
    linarith
  obtain ⟨w₁, h10, h1J, h1s⟩ := haU
  obtain ⟨w₂, h20, h2J, h2s⟩ := haV
  refine ⟨fun i => if i ≤ J then w₁ i else w₂ (2 * J - i), ?_, ?_, ?_⟩
  · simp only [Nat.zero_le, if_true]; exact h10
  · have hnot : ¬ (2 * ⌊K⌋₊ + 2 ≤ J) := by omega
    simp only [hnot, if_false]
    rw [show 2 * J - (2 * ⌊K⌋₊ + 2) = 0 by omega, h20]
  · intro i hi
    by_cases h : i < J
    · simp only [h.le, show i + 1 ≤ J by omega, if_true]
      exact h1s i h
    · have hi1 : ¬ (i + 1 ≤ J) := by omega
      simp only [hi1, if_false]
      have hk : 2 * J - (i + 1) < J := by omega
      have hk2 : 2 * J - (i + 1) + 1 = 2 * J - i := by omega
      have hwi : (if i ≤ J then w₁ i else w₂ (2 * J - i)) = w₂ (2 * J - (i + 1) + 1) := by
        split_ifs with hiJ
        · have hiJ' : i = J := by omega
          rw [hiJ', h1J, show 2 * J - (J + 1) + 1 = J by omega, h2J]
        · rw [hk2]
      rw [hwi]
      rcases h2s (2 * J - (i + 1)) hk with h' | h'
      · left; exact h'.symm
      · right; exact adj_symm h'
