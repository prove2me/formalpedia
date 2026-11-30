-- Prove2me | solution 1 for BourgainUnion.Euclidean.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:11:13.748867+00:00
-- url     : https://prove2.me/submissions/982475b3-0c24-4738-b6ea-7deae6dd1a86

import Mathlib
import Definitions.hex_25.hex_8e.Def_BourgainUnion_Euclidean_AveragingModel

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section

open BourgainUnion.Euclidean

namespace AVGAux

open Classical in
attribute [local instance] Classical.propDecidable

lemma productFactor_succ (η : ℝ) (n : ℕ) :
    productFactor η (n+1) = productFactor η n * (1 + η / (n+1 : ℕ)) := by
  unfold productFactor
  rw [Finset.prod_range_succ]

lemma productFactor_pos (η : ℝ) (hη : 0 ≤ η) (n : ℕ) : 0 < productFactor η n := by
  unfold productFactor
  apply Finset.prod_pos
  intro r _
  have : 0 ≤ η / ((r+1 : ℕ) : ℝ) := by positivity
  linarith

/-- Core averaging step, over a finset of active indices. -/
lemma core {X : Type*} [PseudoMetricSpace X] {ι : Type*} [DecidableEq ι]
    (P : Set X → Set X → Prop) (t s : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hstable : RestrictionStable P) (hpermit : PermitsExtensions P t s)
    (A : Set X) (hA : A.Nonempty) (B : ι → Set X)
    (hBA : ∀ i x, x ∈ B i → x ∉ A) (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hP : ∀ i, P Set.univ (B i)) :
    ∀ n : ℕ, ∀ I : Finset ι, I.card = n → ∀ f : X → H2, LipOn 1 f A →
      ∃ F : X → H2, Set.EqOn F f A ∧
        LipOn (productFactor (max (t-1) (2*(s-1))) n) F (A ∪ ⋃ i ∈ I, B i) := by
  set η := max (t-1) (2*(s-1)) with hηdef
  have hη0 : 0 ≤ η := le_trans (by linarith) (le_max_left _ _)
  intro n
  induction n with
  | zero =>
    intro I hI f hf
    have hI0 : I = ∅ := Finset.card_eq_zero.mp hI
    subst hI0
    refine ⟨f, fun _ _ => rfl, ?_⟩
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty]
    simpa [productFactor] using hf
  | succ n ih =>
    intro I hI f hf
    set Pn := productFactor η n with hPn
    have hPnpos : 0 < Pn := productFactor_pos η hη0 n
    set Y : Set X := A ∪ ⋃ i ∈ I, B i with hY
    -- for each i ∈ I build F_i
    have hstep : ∀ i ∈ I, ∃ Fi : X → H2, Set.EqOn Fi f A ∧
        (∀ x ∈ Y \ B i, ∀ y ∈ Y \ B i, dist (Fi x) (Fi y) ≤ Pn * dist x y) ∧
        (∀ x ∈ B i, ∀ y ∈ B i, dist (Fi x) (Fi y) ≤ t * Pn * dist x y) ∧
        (∀ x ∈ Y \ B i, ∀ y ∈ B i, dist (Fi x) (Fi y) ≤ s * Pn * dist x y) := by
      intro i hi
      have hcard : (I.erase i).card = n := by
        rw [Finset.card_erase_of_mem hi, hI]; rfl
      obtain ⟨G, hGeq, hGlip⟩ := ih (I.erase i) hcard f hf
      have hsub : Y \ B i ⊆ A ∪ ⋃ j ∈ I.erase i, B j := by
        intro x ⟨hxY, hxB⟩
        rcases hxY with hxA | hxU
        · exact Or.inl hxA
        · simp only [Set.mem_iUnion] at hxU
          obtain ⟨j, hj, hxj⟩ := hxU
          have hji : j ≠ i := fun h => hxB (h ▸ hxj)
          right; simp only [Set.mem_iUnion]
          exact ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hxj⟩
      have hBY : B i ⊆ Y := by
        intro x hx; right; simp only [Set.mem_iUnion]; exact ⟨i, hi, hx⟩
      have hPY : P Y (B i) := hstable _ _ _ _ (hP i) (Set.subset_univ _) le_rfl hBY
      have hne : (Y \ B i).Nonempty := by
        obtain ⟨a, ha⟩ := hA
        exact ⟨a, Or.inl ha, fun h => hBA i a h ha⟩
      have hg : LipOn 1 (fun x => Pn⁻¹ • G x) (Y \ B i) := by
        intro x hx y hy
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPnpos),
          ← dist_eq_norm, one_mul]
        have := hGlip x (hsub hx) y (hsub hy)
        rw [inv_mul_le_iff₀ hPnpos]; exact this
      obtain ⟨H, hHeq, hHlip, hHcross, -⟩ := hpermit Y (B i) hBY hPY hne _ hg
      refine ⟨fun x => Pn • H x, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hxYB : x ∈ Y \ B i := ⟨Or.inl hx, fun h => hBA i x h hx⟩
        show Pn • H x = f x
        rw [hHeq hxYB]
        simp only [smul_smul, mul_inv_cancel₀ hPnpos.ne', one_smul]
        exact hGeq hx
      · intro x hx y hy
        show dist (Pn • H x) (Pn • H y) ≤ Pn * dist x y
        rw [hHeq hx, hHeq hy]
        simp only [smul_smul, mul_inv_cancel₀ hPnpos.ne', one_smul]
        exact hGlip x (hsub hx) y (hsub hy)
      · intro x hx y hy
        show dist (Pn • H x) (Pn • H y) ≤ t * Pn * dist x y
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hPnpos]
        have := hHlip x hx y hy
        nlinarith
      · intro x hx y hy
        show dist (Pn • H x) (Pn • H y) ≤ s * Pn * dist x y
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hPnpos]
        have := hHcross x hx y hy
        nlinarith
    choose! Fi hFieq hFiout hFiin hFicross using hstep
    have hcardpos : (0:ℝ) < (n+1 : ℕ) := by positivity
    refine ⟨fun x => ((n+1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ I, Fi i x, ?_, ?_⟩
    · intro x hx
      show ((n+1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ I, Fi i x = f x
      rw [Finset.sum_congr rfl (fun i hi => hFieq i hi hx), Finset.sum_const, hI,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcardpos.ne', one_smul]
    · intro x hx y hy
      -- indicator bounds
      have hterm : ∀ i ∈ I, dist (Fi i x) (Fi i y) ≤
          Pn * (1 + η / 2 * ((if x ∈ B i then 1 else 0) + (if y ∈ B i then 1 else 0))) *
            dist x y := by
        intro i hi
        have hd := dist_nonneg (x := x) (y := y)
        have htη : t ≤ 1 + η / 2 * 2 := by
          have := le_max_left (t-1) (2*(s-1)); linarith
        have hsη : s ≤ 1 + η / 2 * 1 := by
          have := le_max_right (t-1) (2*(s-1)); linarith
        by_cases hxB : x ∈ B i <;> by_cases hyB : y ∈ B i
        · simp only [hxB, hyB, if_true]
          have := hFiin i hi x hxB y hyB
          have h2 : t * Pn * dist x y ≤ Pn * (1 + η / 2 * (1 + 1)) * dist x y := by
            have : t * Pn ≤ Pn * (1 + η / 2 * (1 + 1)) := by nlinarith
            exact mul_le_mul_of_nonneg_right this hd
          linarith
        · simp only [hxB, hyB, if_true, if_false]
          have := hFicross i hi y ⟨hy, hyB⟩ x hxB
          rw [dist_comm (Fi i y), dist_comm y] at this
          have h2 : s * Pn * dist x y ≤ Pn * (1 + η / 2 * (1 + 0)) * dist x y := by
            have : s * Pn ≤ Pn * (1 + η / 2 * (1 + 0)) := by nlinarith
            exact mul_le_mul_of_nonneg_right this hd
          linarith
        · simp only [hxB, hyB, if_true, if_false]
          have := hFicross i hi x ⟨hx, hxB⟩ y hyB
          have h2 : s * Pn * dist x y ≤ Pn * (1 + η / 2 * (0 + 1)) * dist x y := by
            have : s * Pn ≤ Pn * (1 + η / 2 * (0 + 1)) := by nlinarith
            exact mul_le_mul_of_nonneg_right this hd
          linarith
        · simp only [hxB, hyB, if_false]
          have := hFiout i hi x ⟨hx, hxB⟩ y ⟨hy, hyB⟩
          simpa using this
      -- counting
      have hcount : ∀ z : X, ∑ i ∈ I, (if z ∈ B i then (1:ℝ) else 0) ≤ 1 := by
        intro z
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have : (I.filter (fun i => z ∈ B i)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro i hi j hj
          by_contra hij
          simp only [Finset.mem_filter] at hi hj
          exact Set.disjoint_left.mp (hdisj i j hij) hi.2 hj.2
        exact_mod_cast this
      have hsum : ∑ i ∈ I, (1 + η / 2 * ((if x ∈ B i then (1:ℝ) else 0) +
          (if y ∈ B i then 1 else 0))) ≤ (n+1 : ℕ) + η := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
        simp only [Finset.sum_const, hI, nsmul_eq_mul, mul_one]
        have h1 := hcount x; have h2 := hcount y
        have : η / 2 * (∑ i ∈ I, (if x ∈ B i then (1:ℝ) else 0) +
            ∑ i ∈ I, (if y ∈ B i then (1:ℝ) else 0)) ≤ η / 2 * 2 := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      show dist (((n+1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ I, Fi i x) (((n+1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ I, Fi i y) ≤
        productFactor η (n+1) * dist x y
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcardpos), dist_eq_norm,
        ← Finset.sum_sub_distrib]
      have hnorm : ‖∑ i ∈ I, (Fi i x - Fi i y)‖ ≤ Pn * ((n+1 : ℕ) + η) * dist x y := by
        calc ‖∑ i ∈ I, (Fi i x - Fi i y)‖ ≤ ∑ i ∈ I, ‖Fi i x - Fi i y‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ I, Pn * (1 + η / 2 * ((if x ∈ B i then (1:ℝ) else 0) +
              (if y ∈ B i then 1 else 0))) * dist x y := by
              apply Finset.sum_le_sum; intro i hi; rw [← dist_eq_norm]; exact hterm i hi
          _ = Pn * (∑ i ∈ I, (1 + η / 2 * ((if x ∈ B i then (1:ℝ) else 0) +
              (if y ∈ B i then 1 else 0)))) * dist x y := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ Pn * ((n+1 : ℕ) + η) * dist x y := by
              apply mul_le_mul_of_nonneg_right _ dist_nonneg
              exact mul_le_mul_of_nonneg_left hsum hPnpos.le
      rw [productFactor_succ, ← hPn]
      calc ((n+1 : ℕ) : ℝ)⁻¹ * ‖∑ i ∈ I, (Fi i x - Fi i y)‖
          ≤ ((n+1 : ℕ) : ℝ)⁻¹ * (Pn * ((n+1 : ℕ) + η) * dist x y) :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = Pn * (1 + η / ((n+1 : ℕ) : ℝ)) * dist x y := by
            field_simp

lemma prod_bound_exp (η : ℝ) (hη : 0 ≤ η) (m : ℕ) :
    productFactor η m ≤ Real.exp η * (m+1 : ℝ) ^ η := by
  have h1 : productFactor η m ≤ Real.exp (η * (harmonic m : ℝ)) := by
    unfold productFactor
    calc ∏ r ∈ Finset.range m, (1 + η / ((r+1 : ℕ) : ℝ))
        ≤ ∏ r ∈ Finset.range m, Real.exp (η / ((r+1 : ℕ) : ℝ)) := by
          apply Finset.prod_le_prod
          · intro r _; have : 0 ≤ η / ((r+1 : ℕ) : ℝ) := by positivity
            linarith
          · intro r _; have := Real.add_one_le_exp (η / ((r+1 : ℕ) : ℝ)); linarith
      _ = Real.exp (η * (harmonic m : ℝ)) := by
          rw [← Real.exp_sum]; congr 1
          simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _; rw [div_eq_mul_inv]
  have h2 : (harmonic m : ℝ) ≤ 1 + Real.log ((m:ℝ) + 1) := by
    have := harmonic_le_one_add_log m
    have h3 : Real.log (m:ℝ) ≤ Real.log ((m:ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp
      · apply Real.log_le_log (by exact_mod_cast hm) (by linarith)
    linarith
  calc productFactor η m ≤ Real.exp (η * (harmonic m : ℝ)) := h1
    _ ≤ Real.exp (η * (1 + Real.log ((m:ℝ) + 1))) := by
        apply Real.exp_le_exp.mpr; exact mul_le_mul_of_nonneg_left h2 hη
    _ = Real.exp η * (m+1 : ℝ) ^ η := by
        rw [Real.rpow_def_of_pos (by positivity), mul_add, mul_one, Real.exp_add, mul_comm η]

lemma prod_telescope (m : ℕ) :
    ∏ r ∈ Finset.range m, (1 + 1 / ((r+1 : ℕ) : ℝ)) = (m+1 : ℝ) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp

lemma prod_bound_pow (η : ℝ) (hη : 1 ≤ η) (m : ℕ) :
    productFactor η m ≤ (m+1 : ℝ) ^ η := by
  unfold productFactor
  calc ∏ r ∈ Finset.range m, (1 + η / ((r+1 : ℕ) : ℝ))
      ≤ ∏ r ∈ Finset.range m, (1 + 1 / ((r+1 : ℕ) : ℝ)) ^ η := by
        apply Finset.prod_le_prod
        · intro r _; have : 0 ≤ η / ((r+1 : ℕ) : ℝ) := by
            have : (0:ℝ) ≤ η := by linarith
            positivity
          linarith
        · intro r _
          have h0 : (0:ℝ) ≤ 1 / ((r+1 : ℕ) : ℝ) := by positivity
          have hb := one_add_mul_self_le_rpow_one_add
            (s := 1 / ((r+1 : ℕ) : ℝ)) (by linarith) hη
          have : η * (1 / ((r+1 : ℕ) : ℝ)) = η / ((r+1 : ℕ) : ℝ) := by ring
          rw [this] at hb; exact hb
    _ = (m+1 : ℝ) ^ η := by
        rw [Real.finsetProd_rpow _ _ (fun r _ => by positivity), prod_telescope]

end AVGAux

theorem solution {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (P : Set X → Set X → Prop) (t s : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hstable : RestrictionStable P) (hpermit : PermitsExtensions P t s)
    (A : Set X) (hA : A.Nonempty) (m : ℕ) (B : Fin m → Set X)
    (hpart : PartitionComplement A B) (hP : ∀ i, P Set.univ (B i)) :
    let η := max (t-1) (2*(s-1))
    (∀ f : X → H2, LipOn 1 f A → ∃ F : X → H2,
      Set.EqOn F f A ∧ LipOn (productFactor η m) F Set.univ) ∧
    productFactor η m ≤ Real.exp η * (m+1 : ℝ)^η ∧
    (1 ≤ η → productFactor η m ≤ (m+1 : ℝ)^η) := by
  intro η
  have hη0 : 0 ≤ η := le_trans (by linarith) (le_max_left _ _)
  obtain ⟨hcov, -, hdisj⟩ := hpart
  refine ⟨?_, AVGAux.prod_bound_exp η hη0 m, fun h => AVGAux.prod_bound_pow η h m⟩
  intro f hf
  have hBA : ∀ i x, x ∈ B i → x ∉ A := fun i x hx => (hcov x).mpr ⟨i, hx⟩
  obtain ⟨F, hFeq, hFlip⟩ := AVGAux.core P t s ht hs hstable hpermit A hA B hBA hdisj hP m
    Finset.univ (by simp) f hf
  refine ⟨F, hFeq, ?_⟩
  have hY : A ∪ ⋃ i ∈ (Finset.univ : Finset (Fin m)), B i = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ,
      iff_true]
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · obtain ⟨i, hi⟩ := (hcov x).mp hx; exact Or.inr ⟨i, hi⟩
  rw [hY] at hFlip
  exact hFlip
