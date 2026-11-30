-- Prove2me | solution 1 for FourBlockIP350.Main.simplex_midpoints
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:59:57.190876+00:00
-- url     : https://prove2.me/submissions/49d7c2da-1c38-48de-9f08-935f21f24b83

import Mathlib
import Definitions.hex_0c.hex_04.Def_FourBlockIP350_Main_LatticeConvexity

open scoped BigOperators

namespace FourBlockIP350.Main.LAT1

open FourBlockIP350.Main

theorem realVec_add {k : ℕ} (a b : ZVec k) : realVec (a + b) = realVec a + realVec b := by
  funext j; simp [realVec]

theorem realVec_sub {k : ℕ} (a b : ZVec k) : realVec (a - b) = realVec a - realVec b := by
  funext j; simp [realVec]

theorem realVec_smul {k : ℕ} (c : ℤ) (a : ZVec k) : realVec (c • a) = (c : ℝ) • realVec a := by
  funext j; simp [realVec]

theorem realVec_sum {k m : ℕ} (a : Fin m → ℕ) (p : Fin m → ZVec k) :
    realVec (∑ i, (a i : ℤ) • p i) = ∑ i, (a i : ℝ) • realVec (p i) := by
  funext j; simp [realVec, Finset.sum_apply]

theorem realVec_inj {k : ℕ} {a b : ZVec k} (h : realVec a = realVec b) : a = b := by
  funext j; have := congrFun h j; simp [realVec] at this; exact this

theorem mem_hull_iff {E : Type} [AddCommGroup E] [Module ℝ E] {m : ℕ} (v : Fin m → E) (z : E) :
    z ∈ convexHull ℝ (Set.range v) ↔
      ∃ μ : Fin m → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∑ i, μ i • v i = z := by
  classical
  constructor
  · intro hz
    rw [convexHull_range_eq_exists_affineCombination] at hz
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hz
    refine ⟨fun i => if i ∈ s then w i else 0, ?_, ?_, ?_⟩
    · intro i; dsimp only; split_ifs with h
      · exact hw0 i h
      · exact le_refl _
    · rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hw1
    · rw [Finset.affineCombination_eq_linear_combination s v w hw1]
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨μ, h0, h1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) h1
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

theorem coeff_unique {k r : ℕ} {p : Fin (r+1) → ZVec k} (hp : IndependentPoints p)
    (a b : Fin (r+1) → ℝ) (hs : ∑ i, a i = ∑ i, b i)
    (hv : ∑ i, a i • realVec (p i) = ∑ i, b i • realVec (p i)) : a = b := by
  have h := hp (a - b) (by simp [Finset.sum_sub_distrib, hs])
    (by simp [sub_smul, Finset.sum_sub_distrib, hv])
  funext i; have := h i; simp at this; linarith

theorem dilated_coeffs {k r : ℕ} (hk : 0 < k) {p : Fin (r+1) → ZVec k} {z : RVec k}
    (hz : z ∈ DilatedSimplex p) :
    ∃ β : Fin (r+1) → ℝ, (∀ i, 0 ≤ β i) ∧ ∑ i, β i = k ∧ ∑ i, β i • realVec (p i) = z := by
  obtain ⟨μ, h0, h1, hz⟩ := (mem_hull_iff _ _).1 hz
  refine ⟨fun i => (k : ℝ) * μ i, fun i => by have := h0 i; positivity, ?_, ?_⟩
  · rw [← Finset.mul_sum, h1, mul_one]
  · rw [← hz]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [realVec_smul, smul_smul]; push_cast; ring_nf

theorem mem_dilated {k r : ℕ} (hk : 0 < k) {p : Fin (r+1) → ZVec k} (γ : Fin (r+1) → ℝ)
    (h0 : ∀ i, 0 ≤ γ i) (hs : ∑ i, γ i = k) (z : RVec k)
    (hz : ∑ i, γ i • realVec (p i) = z) : z ∈ DilatedSimplex p := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine (mem_hull_iff _ _).2 ⟨fun i => γ i / k, fun i => div_nonneg (h0 i) (by positivity), ?_, ?_⟩
  · rw [← Finset.sum_div, hs, div_self hk']
  · rw [← hz]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [realVec_smul, smul_smul]; congr 1; push_cast; field_simp

theorem exists_sub_sum {m : ℕ} (c : Fin m → ℕ) : ∀ K, K ≤ ∑ i, c i →
    ∃ a : Fin m → ℕ, (∀ i, a i ≤ c i) ∧ ∑ i, a i = K
  | 0, _ => ⟨0, by simp, by simp⟩
  | K+1, h => by
    obtain ⟨a, ha, hs⟩ := exists_sub_sum c K (by omega)
    have : ∃ i, a i < c i := by
      by_contra H; push Not at H
      have : ∑ i, c i ≤ ∑ i, a i := Finset.sum_le_sum (fun i _ => H i)
      omega
    obtain ⟨i, hi⟩ := this
    refine ⟨a + Pi.single i 1, ?_, ?_⟩
    · intro j; by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj, ha j]
    · simp only [Pi.add_apply]; rw [Finset.sum_add_distrib, hs]; simp

theorem points_ne {k r : ℕ} {p : Fin (r+1) → ZVec k} (hp : IndependentPoints p)
    {i j : Fin (r+1)} (hij : i ≠ j) : p i ≠ p j := by
  intro he
  have h := hp (Pi.single i 1 - Pi.single j 1) (by simp [Finset.sum_sub_distrib])
    (by simp [sub_smul, Finset.sum_sub_distrib, he])
  have := h i; simp [hij] at this

theorem simplex_midpoints' {k r : ℕ} (hk : 0 < k) (hr : r ≤ k)
    (p : Fin (r+1) → ZVec k) (hp : IndependentPoints p)
    (w : ZVec k) (hw : realVec w ∈ DilatedSimplex p)
    (hnonvertex : ∀ i, w ≠ (k : ℤ) • p i) :
    ∃ u v : ZVec k, realVec u ∈ DilatedSimplex p ∧ realVec v ∈ DilatedSimplex p ∧
      u ≠ v ∧ u + v = (2 : ℤ) • w := by
  classical
  obtain ⟨β, hβ0, hβs, hβw⟩ := dilated_coeffs hk hw
  by_cases hint : ∀ i, ∃ n : ℕ, β i = n
  · choose b hb using hint
    have hbs : ∑ i, b i = k := by
      have : (∑ i, (b i : ℝ)) = k := by simp_rw [← hb]; exact hβs
      exact_mod_cast this
    have two : ∃ i j, i ≠ j ∧ 1 ≤ b i ∧ 1 ≤ b j := by
      by_contra H
      push Not at H
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := b)
        (by omega)
      have hz : ∀ j, j ≠ i → b j = 0 := by
        intro j hj
        by_contra hb0
        exact hj (by
          by_contra hji
          exact absurd (H j i hji (by omega)) (by omega))
      have hbi : b i = k := by
        rw [← hbs, Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)]
      apply hnonvertex i
      apply realVec_inj
      rw [← hβw, realVec_smul, Finset.sum_eq_single i]
      · rw [hb i, hbi]; simp
      · intro j _ hj; rw [hb j, hz j hj]; simp
      · simp
    obtain ⟨i, j, hij, hi, hj⟩ := two
    refine ⟨w - p i + p j, w + p i - p j, ?_, ?_, ?_, ?_⟩
    · refine mem_dilated hk (β - Pi.single i 1 + Pi.single j 1) ?_ ?_ _ ?_
      · intro l
        have hl := hβ0 l
        have hi' : (1 : ℝ) ≤ β i := by rw [hb i]; exact_mod_cast hi
        by_cases hli : l = i
        · subst hli; simp [hij]; linarith
        · by_cases hlj : l = j
          · subst hlj; simp [hli]; linarith
          · simp [hli, hlj]; linarith
      · simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hβs]
      · simp [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hβw,
          realVec_add, realVec_sub]
    · refine mem_dilated hk (β + Pi.single i 1 - Pi.single j 1) ?_ ?_ _ ?_
      · intro l
        have hl := hβ0 l
        have hj' : (1 : ℝ) ≤ β j := by rw [hb j]; exact_mod_cast hj
        by_cases hlj : l = j
        · subst hlj; simp [Ne.symm hij]; linarith
        · by_cases hli : l = i
          · subst hli; simp [hlj]; linarith
          · simp [hli, hlj]; linarith
      · simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hβs]
      · simp [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hβw,
          realVec_add, realVec_sub]
    · intro he
      apply points_ne hp hij
      funext l
      have := congrFun he l
      simp at this
      linarith
    · funext l; simp; ring
  · push Not at hint
    obtain ⟨i0, hi0⟩ := hint
    let c : Fin (r+1) → ℕ := fun i => (⌊2 * β i⌋).toNat
    have hc : ∀ i, ((c i : ℤ) : ℝ) ≤ 2 * β i ∧ 2 * β i - 1 < ((c i : ℤ) : ℝ) := by
      intro i
      have h0 : 0 ≤ ⌊2 * β i⌋ := Int.floor_nonneg.2 (by linarith [hβ0 i])
      have : ((c i : ℕ) : ℤ) = ⌊2 * β i⌋ := Int.toNat_of_nonneg h0
      rw [this]
      exact ⟨Int.floor_le _, Int.sub_one_lt_floor _⟩
    have hcs : k ≤ ∑ i, c i := by
      have h1 : (2 * (k : ℝ) - (r + 1)) < ((∑ i, (c i : ℤ) : ℤ) : ℝ) := by
        push_cast
        have := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
          (fun i _ => (hc i).2)
        simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hβs] at this
        simpa using this
      have h2 : (2 * (k : ℤ) - (r + 1)) < (∑ i, (c i : ℤ)) := by exact_mod_cast h1
      have h3 : ((∑ i, c i : ℕ) : ℤ) = ∑ i, (c i : ℤ) := by push_cast; rfl
      omega
    obtain ⟨a, hac, has⟩ := exists_sub_sum c k hcs
    let u : ZVec k := ∑ i, (a i : ℤ) • p i
    have hu : realVec u = ∑ i, (a i : ℝ) • realVec (p i) := realVec_sum a p
    refine ⟨u, (2 : ℤ) • w - u, ?_, ?_, ?_, ?_⟩
    · refine mem_dilated hk (fun i => (a i : ℝ)) (fun i => by positivity) ?_ _ hu.symm
      exact_mod_cast has
    · refine mem_dilated hk (fun i => 2 * β i - a i) ?_ ?_ _ ?_
      · intro i
        have h1 := (hc i).1
        have h2 : ((a i : ℕ) : ℝ) ≤ ((c i : ℕ) : ℝ) := by exact_mod_cast hac i
        have : ((c i : ℕ) : ℝ) = ((c i : ℤ) : ℝ) := by norm_cast
        linarith
      · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hβs]
        have : (∑ i, (a i : ℝ)) = k := by exact_mod_cast has
        rw [this]; ring
      · rw [realVec_sub, realVec_smul, hu, ← hβw]
        simp [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    · intro he
      have huw : u = w := by
        funext l; have := congrFun he l; simp at this; linarith
      have hco : β = fun i => (a i : ℝ) := by
        apply coeff_unique hp
        · rw [hβs]; exact_mod_cast has.symm
        · rw [hβw, ← hu, huw]
      exact hi0 (a i0) (congrFun hco i0)
    · abel
end FourBlockIP350.Main.LAT1

open FourBlockIP350.Main in
theorem solution {k r : ℕ} (hk : 0 < k) (hr : r ≤ k)
    (p : Fin (r+1) → ZVec k) (hp : IndependentPoints p)
    (w : ZVec k) (hw : realVec w ∈ DilatedSimplex p)
    (hnonvertex : ∀ i, w ≠ (k : ℤ) • p i) :
    ∃ u v : ZVec k, realVec u ∈ DilatedSimplex p ∧ realVec v ∈ DilatedSimplex p ∧
      u ≠ v ∧ u + v = (2 : ℤ) • w :=
  FourBlockIP350.Main.LAT1.simplex_midpoints' hk hr p hp w hw hnonvertex
