-- Prove2me | solution 1 for Lyu2026GHZDepth.thm1_threshold
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:49:54.98342+00:00
-- url     : https://prove2.me/submissions/7b72eb58-0d58-4173-98bf-2717406faec9

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib




namespace ChvatalPolytopes.Perfect

open Finset

/-- Conic Carathéodory: a nonnegative combination can be rewritten as a nonnegative combination
with linearly independent support. -/
theorem caratheodory_cone_P {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E]
    [Module ℝ E] (v : ι → E) :
    ∀ (n : ℕ) (t : ι → ℝ), (univ.filter fun i => t i ≠ 0).card = n → (∀ i, 0 ≤ t i) →
    ∃ t' : ι → ℝ, (∀ i, 0 ≤ t' i) ∧ ∑ i, t' i • v i = ∑ i, t i • v i ∧
      LinearIndepOn ℝ v (↑(univ.filter fun i => t' i ≠ 0) : Set ι) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t hn ht
  by_cases hli : LinearIndepOn ℝ v (↑(univ.filter fun i => t i ≠ 0) : Set ι)
  · exact ⟨t, ht, rfl, hli⟩
  · rw [linearIndepOn_finset_iff] at hli
    push_neg at hli
    obtain ⟨g, hg0, i₁, hi₁, hgi₁⟩ := hli
    have hi₁' : t i₁ ≠ 0 := (Finset.mem_filter.1 hi₁).2
    -- a relation with some positive coefficient, supported in the support of t
    have key : ∃ g'' : ι → ℝ, ∑ i, g'' i • v i = 0 ∧ (∀ i, t i = 0 → g'' i = 0) ∧
        ∃ i, 0 < g'' i := by
      set g1 : ι → ℝ := fun i => if t i ≠ 0 then g i else 0 with hg1
      have hsum1 : ∑ i, g1 i • v i = 0 := by
        rw [← hg0, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        simp only [hg1]
        split_ifs <;> simp
      have hsupp1 : ∀ i, t i = 0 → g1 i = 0 := by
        intro i hi; simp [hg1, hi]
      have hg1i₁ : g1 i₁ = g i₁ := by simp [hg1, hi₁']
      rcases lt_or_gt_of_ne hgi₁ with hneg | hpos
      · refine ⟨fun i => -g1 i, ?_, ?_, ⟨i₁, ?_⟩⟩
        · simp [neg_smul, Finset.sum_neg_distrib, hsum1]
        · intro i hi; simp [hsupp1 i hi]
        · simp only [hg1i₁]; linarith
      · exact ⟨g1, hsum1, hsupp1, ⟨i₁, by rw [hg1i₁]; exact hpos⟩⟩
    obtain ⟨g'', hsum, hsupp, hpos⟩ := key
    have hne : (univ.filter fun i => 0 < g'' i).Nonempty := by
      obtain ⟨i, hi⟩ := hpos
      exact ⟨i, by simp [hi]⟩
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ (fun i => t i / g'' i) hne
    have hgi₀ : 0 < g'' i₀ := (Finset.mem_filter.1 hi₀).2
    set θ : ℝ := t i₀ / g'' i₀ with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (ht i₀) hgi₀.le
    set t'' : ι → ℝ := fun i => t i - θ * g'' i with ht''
    have ht''0 : ∀ i, 0 ≤ t'' i := by
      intro i
      simp only [ht'']
      by_cases hgi : 0 < g'' i
      · have := hmin i (by simp [hgi])
        rw [hθ] at this ⊢
        rw [le_div_iff₀ hgi] at this
        linarith
      · push_neg at hgi
        have := ht i
        nlinarith
    have ht''i₀ : t'' i₀ = 0 := by
      simp only [ht'', hθ]
      rw [div_mul_cancel₀ _ hgi₀.ne', sub_self]
    have hti₀ : t i₀ ≠ 0 := by
      intro h
      have := hsupp i₀ h
      linarith
    have hsub : (univ.filter fun i => t'' i ≠ 0) ⊆ (univ.filter fun i => t i ≠ 0).erase i₀ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro rfl; exact hi ht''i₀
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        apply hi
        simp [ht'', hsupp i h, h]
    have hcard : (univ.filter fun i => t'' i ≠ 0).card < n := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simp [hti₀]), hn] at h1
      have : 1 ≤ n := by
        rw [← hn]
        exact Finset.card_pos.2 ⟨i₀, by simp [hti₀]⟩
      omega
    have hsum'' : ∑ i, t'' i • v i = ∑ i, t i • v i := by
      simp only [ht'', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hsum,
        smul_zero, sub_zero]
    obtain ⟨t', ht', hs', hli'⟩ := ih _ hcard t'' rfl ht''0
    exact ⟨t', ht', hs'.trans hsum'', hli'⟩

/-- A finitely generated cone in a finite-dimensional real normed space is closed. -/
theorem cone_isClosed_P {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : ι → E) :
    IsClosed {x : E | ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ x = ∑ i, t i • v i} := by
  classical
  have hrepr : {x : E | ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ x = ∑ i, t i • v i} =
      ⋃ s : {s : Finset ι // LinearIndepOn ℝ v (↑s : Set ι)},
        (Fintype.linearCombination ℝ (fun i : (s.1 : Set ι) => v i)) ''
          {t : (s.1 : Set ι) → ℝ | ∀ i, 0 ≤ t i} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨t', ht', hsum, hli⟩ := caratheodory_cone_P v _ t rfl ht
      refine Set.mem_iUnion.2 ⟨⟨_, hli⟩, ?_⟩
      refine ⟨fun i => t' i, fun i => ht' i, ?_⟩
      rw [Fintype.linearCombination_apply, ← hsum]
      change ∑ i : (univ.filter fun i => t' i ≠ 0), t' i • v i = _
      rw [Finset.sum_coe_sort (univ.filter fun i => t' i ≠ 0) (fun i => t' i • v i)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    · intro hx
      obtain ⟨s, hx⟩ := Set.mem_iUnion.1 hx
      obtain ⟨t, ht, rfl⟩ := hx
      refine ⟨fun i => if h : i ∈ s.1 then t ⟨i, h⟩ else 0, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs with h
        · exact ht ⟨i, h⟩
        · exact le_rfl
      · rw [Fintype.linearCombination_apply]
        dsimp only
        have h1 : ∑ i : s.1, t i • v i =
            ∑ i : s.1, (if h : (i : ι) ∈ s.1 then t ⟨i, h⟩ else 0) • v i := by
          apply Finset.sum_congr rfl; intro i _; simp [i.2]
        change ∑ i : s.1, t i • v i = _
        rw [h1, Finset.sum_coe_sort s.1 (fun i => (if h : i ∈ s.1 then t ⟨i, h⟩ else 0) • v i)]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simp [hi]
  rw [hrepr]
  apply isClosed_iUnion_of_finite
  intro s
  have hinj : LinearMap.ker (Fintype.linearCombination ℝ (fun i : (s.1 : Set ι) => v i)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    rw [Fintype.linearCombination_apply] at hg
    have := Fintype.linearIndependent_iff.1 s.2 g hg
    funext i
    exact this i
  have hemb := LinearMap.isClosedEmbedding_of_injective hinj
  apply hemb.isClosedMap
  have : {t : (s.1 : Set ι) → ℝ | ∀ i, 0 ≤ t i} = ⋂ i, {t : (s.1 : Set ι) → ℝ | 0 ≤ t i} := by
    ext t; simp
  rw [this]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

/-- Representation of a continuous linear functional on `W → ℝ` in the standard basis. -/
theorem dual_repr_P {W : Type*} [Fintype W] [DecidableEq W] (f : StrongDual ℝ (W → ℝ))
    (z : W → ℝ) : f z = ∑ w, z w * f (fun j => if w = j then 1 else 0) := by
  have := LinearMap.pi_apply_eq_sum_univ (f : (W → ℝ) →ₗ[ℝ] ℝ) z
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
  exact this

/-- Generators of the homogenized cone of the system `x ≥ 0`, `A x ≤ b`. -/
def farkasGen {V J : Type*} [DecidableEq V] (a : J → V → ℝ) (b : J → ℝ) :
    J ⊕ V ⊕ Unit → (Option V → ℝ)
  | Sum.inl i => fun w => w.elim (b i) (a i)
  | Sum.inr (Sum.inl u) => fun w => w.elim 0 (fun u' => if u = u' then -1 else 0)
  | Sum.inr (Sum.inr _) => fun w => w.elim 1 (fun _ => 0)

theorem farkas_eval_some_P {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
    (a : J → V → ℝ) (b : J → ℝ) (t : J ⊕ V ⊕ Unit → ℝ) (u : V) :
    (∑ k, t k • farkasGen a b k) (some u) =
      ∑ i, t (Sum.inl i) * a i u - t (Sum.inr (Sum.inl u)) := by
  simp [Finset.sum_apply, Fintype.sum_sum_type, farkasGen, mul_ite]
  ring

theorem farkas_eval_none_P {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
    (a : J → V → ℝ) (b : J → ℝ) (t : J ⊕ V ⊕ Unit → ℝ) :
    (∑ k, t k • farkasGen a b k) none =
      ∑ i, t (Sum.inl i) * b i + t (Sum.inr (Sum.inr ())) := by
  simp [Finset.sum_apply, Fintype.sum_sum_type, farkasGen]

/-- Farkas-type lemma / LP duality for a bounded-above objective over `x ≥ 0`, `A x ≤ b`. -/
theorem farkas_P {V : Type*} [Fintype V] [DecidableEq V] {J : Type*} [Fintype J]
    (a : J → V → ℝ) (b : J → ℝ) (x₀ : V → ℝ)
    (hx₀ : (∀ u, 0 ≤ x₀ u) ∧ ∀ i, ∑ u, a i u * x₀ u ≤ b i) (c : V → ℝ) (β : ℝ)
    (hbound : ∀ x : V → ℝ, (∀ u, 0 ≤ x u) → (∀ i, ∑ u, a i u * x u ≤ b i) →
      ∑ u, c u * x u ≤ β) :
    ∃ lam : J → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ u, c u ≤ ∑ i, lam i * a i u) ∧
      ∑ i, lam i * b i ≤ β := by
  classical
  set K : Set (Option V → ℝ) :=
    {z | ∃ t : J ⊕ V ⊕ Unit → ℝ, (∀ k, 0 ≤ t k) ∧ z = ∑ k, t k • farkasGen a b k} with hK
  set z₀ : Option V → ℝ := fun w => w.elim β c with hz₀def
  by_cases hz₀ : z₀ ∈ K
  · obtain ⟨t, ht, hz⟩ := hz₀
    refine ⟨fun i => t (Sum.inl i), fun i => ht _, ?_, ?_⟩
    · intro u
      have h1 := congrFun hz (some u)
      rw [farkas_eval_some_P] at h1
      have h2 : z₀ (some u) = c u := rfl
      have := ht (Sum.inr (Sum.inl u))
      linarith
    · have h1 := congrFun hz none
      rw [farkas_eval_none_P] at h1
      have h2 : z₀ none = β := rfl
      have := ht (Sum.inr (Sum.inr ()))
      linarith
  · exfalso
    have hKconv : Convex ℝ K := by
      rintro z1 ⟨t1, ht1, rfl⟩ z2 ⟨t2, ht2, rfl⟩ p q hp hq hpq
      refine ⟨fun k => p * t1 k + q * t2 k, fun k => add_nonneg (mul_nonneg hp (ht1 k))
        (mul_nonneg hq (ht2 k)), ?_⟩
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    have hKclosed : IsClosed K := cone_isClosed_P (farkasGen a b)
    obtain ⟨f, u₀, hfK, hfz₀⟩ := geometric_hahn_banach_closed_point hKconv hKclosed hz₀
    have h0K : (0 : Option V → ℝ) ∈ K := ⟨0, fun _ => le_rfl, by simp⟩
    have hu₀ : 0 < u₀ := by have := hfK 0 h0K; simpa using this
    have hscale : ∀ z ∈ K, ∀ r : ℝ, 0 ≤ r → r • z ∈ K := by
      rintro z ⟨t, ht, rfl⟩ r hr
      refine ⟨fun k => r * t k, fun k => mul_nonneg hr (ht k), ?_⟩
      simp only [Finset.smul_sum, mul_smul]
    have hfK' : ∀ z ∈ K, f z ≤ 0 := by
      intro z hz
      by_contra hpos
      push Not at hpos
      have hr : 0 ≤ u₀ / f z + 1 := by positivity
      have := hfK _ (hscale z hz _ hr)
      rw [map_smul, smul_eq_mul, add_mul, div_mul_cancel₀ _ hpos.ne'] at this
      linarith
    have hgen : ∀ k, farkasGen a b k ∈ K := by
      intro k
      refine ⟨Pi.single k 1, fun k' => ?_, ?_⟩
      · by_cases h : k' = k
        · subst h; simp
        · simp [h]
      · simp [Pi.single_apply, ite_smul, Finset.sum_ite_eq']
    set e : Option V → (Option V → ℝ) := fun w => fun j => if w = j then 1 else 0 with he
    set xv : V → ℝ := fun u => f (e (some u)) with hxv
    set τ : ℝ := f (e none) with hτ
    have hrep : ∀ z : Option V → ℝ, f z = z none * τ + ∑ u, z (some u) * xv u := by
      intro z
      rw [dual_repr_P f z, Fintype.sum_option]
    have hx_nonneg : ∀ u, 0 ≤ xv u := by
      intro u
      have := hfK' _ (hgen (Sum.inr (Sum.inl u)))
      rw [hrep] at this
      simp [farkasGen, Finset.sum_ite_eq] at this
      linarith
    have hτ0 : τ ≤ 0 := by
      have := hfK' _ (hgen (Sum.inr (Sum.inr ())))
      rw [hrep] at this
      simpa [farkasGen] using this
    have hrow : ∀ i, b i * τ + ∑ u, a i u * xv u ≤ 0 := by
      intro i
      have := hfK' _ (hgen (Sum.inl i))
      rw [hrep] at this
      simpa [farkasGen] using this
    have hobj : 0 < β * τ + ∑ u, c u * xv u := by
      have := hfz₀
      rw [hrep] at this
      have h2 : z₀ none = β := rfl
      have h3 : ∀ u, z₀ (some u) = c u := fun u => rfl
      have h4 : ∑ u, z₀ (some u) * xv u = ∑ u, c u * xv u :=
        Finset.sum_congr rfl (fun u _ => by rw [h3 u])
      rw [h2, h4] at this
      linarith
    rcases lt_or_eq_of_le hτ0 with hneg | hzero
    · -- τ < 0: scale to a feasible point
      have hpos : 0 < -τ := by linarith
      set y : V → ℝ := fun u => xv u / (-τ) with hy
      have hy0 : ∀ u, 0 ≤ y u := fun u => div_nonneg (hx_nonneg u) hpos.le
      have hyb : ∀ i, ∑ u, a i u * y u ≤ b i := by
        intro i
        have : ∑ u, a i u * y u = (∑ u, a i u * xv u) / (-τ) := by
          rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro u _; simp [hy, mul_div_assoc]
        rw [this, div_le_iff₀ hpos]
        have := hrow i
        linarith
      have := hbound y hy0 hyb
      have h2 : ∑ u, c u * y u = (∑ u, c u * xv u) / (-τ) := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro u _; simp [hy, mul_div_assoc]
      rw [h2, div_le_iff₀ hpos] at this
      linarith
    · -- τ = 0: unbounded direction
      rw [hzero] at hrow hobj
      simp only [mul_zero, zero_add] at hrow hobj
      set σ := ∑ u, c u * xv u with hσ
      have hx₀b := hbound x₀ hx₀.1 hx₀.2
      set r : ℝ := (β - ∑ u, c u * x₀ u) / σ + 1 with hr
      have hr0 : 0 ≤ r := by
        have : 0 ≤ (β - ∑ u, c u * x₀ u) / σ := div_nonneg (by linarith) hobj.le
        linarith
      set y : V → ℝ := fun u => x₀ u + r * xv u with hy
      have hy0 : ∀ u, 0 ≤ y u := fun u => add_nonneg (hx₀.1 u) (mul_nonneg hr0 (hx_nonneg u))
      have hyb : ∀ i, ∑ u, a i u * y u ≤ b i := by
        intro i
        have : ∑ u, a i u * y u = ∑ u, a i u * x₀ u + r * ∑ u, a i u * xv u := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro u _; simp only [hy]; ring
        rw [this]
        have h1 := hx₀.2 i
        have h2 : r * ∑ u, a i u * xv u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0 (hrow i)
        linarith
      have := hbound y hy0 hyb
      have h2 : ∑ u, c u * y u = ∑ u, c u * x₀ u + r * σ := by
        rw [hσ, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _; simp only [hy]; ring
      rw [h2, hr, add_mul, div_mul_cancel₀ _ hobj.ne'] at this
      linarith

end ChvatalPolytopes.Perfect


open Finset

namespace Lyu2026GHZDepth

/-- fourth roots of unity -/
noncomputable def zeta (a : ZMod 4) : ℂ := (![1, Complex.I, -1, -Complex.I] : Fin 4 → ℂ) a

lemma zeta_add (a b : ZMod 4) : zeta (a + b) = zeta a * zeta b := by
  fin_cases a <;> fin_cases b <;> simp [zeta] <;> try rfl

lemma zeta_zero : zeta 0 = 1 := by simp [zeta]

lemma zeta_neg (a : ZMod 4) : zeta (-a) = star (zeta a) := by
  fin_cases a <;> simp [zeta] <;> try rfl

lemma zeta_ne_one (a : ZMod 4) (h : a ≠ 0) : zeta a ≠ 1 := by
  fin_cases a
  · exact absurd rfl h
  all_goals simp [zeta, Complex.ext_iff] <;> norm_num

lemma zeta_norm (a : ZMod 4) : ‖zeta a‖ = 1 := by
  fin_cases a <;> simp [zeta]

lemma zeta_sum {α : Type*} (s : Finset α) (f : α → ZMod 4) :
    zeta (∑ a ∈ s, f a) = ∏ a ∈ s, zeta (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zeta_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, zeta_add, ih]

/-- character sum vanishes for non-constant coefficient -/
lemma char_sum_zero {α : Type*} [DecidableEq α] [Fintype α] (P : Finset α) (c : α → ZMod 4)
    {i j : α} (hi : i ∈ P) (hj : j ∈ P) (hij : c i ≠ c j) :
    ∑ θ ∈ (univ : Finset (α → ZMod 4)).filter (fun θ => ∑ B ∈ P, θ B = 0),
      zeta (∑ B ∈ P, c B * θ B) = 0 := by
  have hne : i ≠ j := fun h => hij (by rw [h])
  set S := ∑ θ ∈ (univ : Finset (α → ZMod 4)).filter (fun θ => ∑ B ∈ P, θ B = 0),
      zeta (∑ B ∈ P, c B * θ B) with hS
  let δ : α → ZMod 4 := Pi.single i 1 - Pi.single j 1
  have hδsum : ∑ B ∈ P, δ B = 0 := by
    simp only [δ, Pi.sub_apply, sum_sub_distrib]
    rw [sum_eq_single i, sum_eq_single j]
    · simp [Pi.single_apply, hne, hne.symm]
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd hj h
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd hi h
  have hδc : ∑ B ∈ P, c B * δ B = c i - c j := by
    simp only [δ, Pi.sub_apply, mul_sub, sum_sub_distrib]
    rw [sum_eq_single i, sum_eq_single j]
    · simp [Pi.single_apply, hne, hne.symm]
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd hj h
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd hi h
  have h2 : S = zeta (c i - c j) * S := by
    rw [hS, mul_sum]
    refine sum_nbij' (fun θ => θ - δ) (fun θ => θ + δ) ?_ ?_ ?_ ?_ ?_
    · intro θ hθ
      simp only [mem_filter, mem_univ, true_and] at hθ ⊢
      simp only [Pi.sub_apply]; rw [sum_sub_distrib, hθ, hδsum, sub_zero]
    · intro θ hθ
      simp only [mem_filter, mem_univ, true_and] at hθ ⊢
      simp only [Pi.add_apply]; rw [sum_add_distrib, hθ, hδsum, add_zero]
    · intro θ _; simp
    · intro θ _; simp
    · intro θ _
      have : ∑ B ∈ P, c B * (θ - δ) B = ∑ B ∈ P, c B * θ B - (c i - c j) := by
        rw [← hδc, ← sum_sub_distrib]
        refine sum_congr rfl fun B _ => by simp [mul_sub]
      rw [this, ← zeta_add]; simp
  have hz : zeta (c i - c j) ≠ 1 := zeta_ne_one _ (sub_ne_zero.mpr hij)
  have : (1 - zeta (c i - c j)) * S = 0 := by rw [sub_mul, one_mul, ← h2, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h).symm hz
  · exact h


section states

variable {N : ℕ}

open Classical in
noncomputable def phi0 (θ : ZMod 4) (B : Finset (Fin N)) (b : B → Bool) : ℂ :=
  if (∀ i, b i = false) then 1 else if (∀ i, b i = true) then zeta θ else 0

noncomputable def psi0 (π : QPartition N) (θ : Finset (Fin N) → ZMod 4) (z : Str N) : ℂ :=
  ∏ B ∈ π.parts, phi0 (θ B) B (fun i => z i)

/-- `z` is all-ones on `B` -/
def Tb (z : Str N) (B : Finset (Fin N)) : Prop := ∀ i ∈ B, z i = true

open Classical in
lemma phi_eval {B : Finset (Fin N)} (hB : B.Nonempty) {z : Str N}
    (hc : ∀ i ∈ B, ∀ j ∈ B, z i = z j) (θ : ZMod 4) :
    phi0 θ B (fun i => z i) = if Tb z B then zeta θ else 1 := by
  obtain ⟨i0, hi0⟩ := hB
  by_cases h : z i0 = true
  · have hT : Tb z B := fun i hi => by rw [hc i hi i0 hi0]; exact h
    have hnf : ¬ ∀ i : B, z i = false := fun H => by have := H ⟨i0, hi0⟩; simp [h] at this
    simp only [phi0, hnf, if_false, if_pos hT]
    rw [if_pos]; exact fun i => hT i i.2
  · have hf : z i0 = false := by simpa using h
    have hT : ¬ Tb z B := fun H => h (H i0 hi0)
    have hall : ∀ i : B, z i = false := fun i => by rw [hc i i.2 i0 hi0]; exact hf
    simp [phi0, hall, hT]

open Classical in
lemma phi_zero {B : Finset (Fin N)} {z : Str N}
    (hc : ¬ ∀ i ∈ B, ∀ j ∈ B, z i = z j) (θ : ZMod 4) :
    phi0 θ B (fun i => z i) = 0 := by
  push_neg at hc
  obtain ⟨i, hi, j, hj, hij⟩ := hc
  have h1 : ¬ ∀ k : B, z k = false := fun H => by
    have a := H ⟨i, hi⟩; have b := H ⟨j, hj⟩; simp at a b; exact hij (by rw [a, b])
  have h2 : ¬ ∀ k : B, z k = true := fun H => by
    have a := H ⟨i, hi⟩; have b := H ⟨j, hj⟩; simp at a b; exact hij (by rw [a, b])
  unfold phi0
  rw [if_neg h1, if_neg h2]

lemma psi0_of_not_bc (π : QPartition N) (θ) {z : Str N} (h : ¬ BlockConst π z) :
    psi0 π θ z = 0 := by
  unfold BlockConst at h
  push_neg at h
  obtain ⟨B, hB, hnc⟩ := h
  unfold psi0
  refine prod_eq_zero hB (phi_zero ?_ _)
  push_neg; exact hnc

open Classical in
lemma psi0_of_bc (π : QPartition N) (θ) {z : Str N} (h : BlockConst π z) :
    psi0 π θ z = ∏ B ∈ π.parts, (if Tb z B then zeta (θ B) else 1) := by
  unfold psi0
  refine prod_congr rfl fun B hB => ?_
  exact phi_eval (π.nonempty_of_mem_parts hB) (h B hB) _

open Classical in
/-- coefficient vector -/
noncomputable def cc (u v : Str N) (B : Finset (Fin N)) : ZMod 4 :=
  (if Tb u B then 1 else 0) - (if Tb v B then 1 else 0)

open Classical in
lemma psi0_mul_conj (π : QPartition N) (θ) {u v : Str N} (hu : BlockConst π u)
    (hv : BlockConst π v) :
    psi0 π θ u * star (psi0 π θ v) = zeta (∑ B ∈ π.parts, cc u v B * θ B) := by
  rw [psi0_of_bc π θ hu, psi0_of_bc π θ hv, star_prod, ← prod_mul_distrib, zeta_sum]
  refine prod_congr rfl fun B _ => ?_
  have h1 : zeta (θ B) * star (zeta (θ B)) = 1 := by
    rw [← zeta_neg, ← zeta_add]; simp [zeta_zero]
  have h1' : zeta (θ B) * (starRingEnd ℂ) (zeta (θ B)) = 1 := h1
  unfold cc
  by_cases a : Tb u B <;> by_cases b : Tb v B <;> simp [a, b, zeta_zero, h1', zeta_neg]

end states

section sums

variable {N : ℕ}

open Classical in
lemma ccval (a b : Prop) :
    (((if a then (1 : ZMod 4) else 0) - (if b then 1 else 0) = 0 → (a ↔ b)) ∧
     ((if a then (1 : ZMod 4) else 0) - (if b then 1 else 0) = 1 → a ∧ ¬ b) ∧
     ((if a then (1 : ZMod 4) else 0) - (if b then 1 else 0) = -1 → ¬ a ∧ b)) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb] <;> decide

lemma bc_zero (π : QPartition N) : BlockConst π (zeroStr N) := fun _ _ _ _ _ _ => rfl
lemma bc_one (π : QPartition N) : BlockConst π (oneStr N) := fun _ _ _ _ _ _ => rfl

lemma bc_part {π : QPartition N} {u : Str N} (hu : BlockConst π u) (i : Fin N) :
    u i = true ↔ Tb u (π.part i) := by
  have hi : i ∈ π.part i := π.mem_part (mem_univ i)
  have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
  constructor
  · intro h j hj; rw [hu _ hm j hj i hi]; exact h
  · intro h; exact h i hi

/-- the admissible phase vectors -/
def Theta (π : QPartition N) : Finset (Finset (Fin N) → ZMod 4) :=
  (univ : Finset (Finset (Fin N) → ZMod 4)).filter (fun θ => ∑ B ∈ π.parts, θ B = 0)

lemma Theta_card_pos (π : QPartition N) : 0 < (Theta π).card := by
  apply Finset.card_pos.mpr
  exact ⟨0, by simp [Theta]⟩

/-- the coherence pattern kept by the twirl -/
def Dcond (u v : Str N) : Prop :=
  u = v ∨ (u = oneStr N ∧ v = zeroStr N) ∨ (u = zeroStr N ∧ v = oneStr N)

lemma Tb_one {π : QPartition N} {B} (hB : B ∈ π.parts) : Tb (oneStr N) B := fun _ _ => rfl
lemma Tb_zero {π : QPartition N} {B} (hB : B ∈ π.parts) : ¬ Tb (zeroStr N) B := by
  intro h
  obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts hB
  have := h i hi
  simp [zeroStr] at this

open Classical in
lemma D_of_const (hN : 0 < N) {π : QPartition N} {u v : Str N} (hu : BlockConst π u)
    (hv : BlockConst π v) (hcon : ∀ i ∈ π.parts, ∀ j ∈ π.parts, cc u v i = cc u v j) :
    Dcond u v := by
  have hB0 : π.part ⟨0, hN⟩ ∈ π.parts := π.part_mem.2 (mem_univ _)
  set B0 := π.part ⟨0, hN⟩
  have key := fun B (hB : B ∈ π.parts) => ccval (Tb u B) (Tb v B)
  by_cases a : Tb u B0 <;> by_cases b : Tb v B0
  · left
    have h0 : cc u v B0 = 0 := by simp [cc, a, b]
    funext i
    have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
    have := (key _ hm).1 (by have hh := hcon _ hm _ hB0; rw [h0] at hh; exact hh)
    apply Bool.eq_iff_iff.mpr
    rw [bc_part hu, bc_part hv]; exact this
  · right; left
    have h0 : cc u v B0 = 1 := by simp [cc, a, b]
    constructor
    · funext i
      have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
      have := ((key _ hm).2.1 (by have hh := hcon _ hm _ hB0; rw [h0] at hh; exact hh)).1
      simpa [oneStr] using (bc_part hu i).2 this
    · funext i
      have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
      have := ((key _ hm).2.1 (by have hh := hcon _ hm _ hB0; rw [h0] at hh; exact hh)).2
      have h2 : ¬ v i = true := fun h => this ((bc_part hv i).1 h)
      simpa [zeroStr] using h2
  · right; right
    have h0 : cc u v B0 = -1 := by simp [cc, a, b]
    constructor
    · funext i
      have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
      have := ((key _ hm).2.2 (by have hh := hcon _ hm _ hB0; rw [h0] at hh; exact hh)).1
      have h2 : ¬ u i = true := fun h => this ((bc_part hu i).1 h)
      simpa [zeroStr] using h2
    · funext i
      have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
      have := ((key _ hm).2.2 (by have hh := hcon _ hm _ hB0; rw [h0] at hh; exact hh)).2
      simpa [oneStr] using (bc_part hv i).2 this
  · left
    have h0 : cc u v B0 = 0 := by simp [cc, a, b]
    funext i
    have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
    have := (key _ hm).1 (by have hh := hcon _ hm _ hB0; rw [h0] at hh; exact hh)
    apply Bool.eq_iff_iff.mpr
    rw [bc_part hu, bc_part hv]; exact this

open Classical in
lemma sum_theta (hN : 0 < N) (π : QPartition N) {u v : Str N} (hu : BlockConst π u) (hv : BlockConst π v) :
    ∑ θ ∈ Theta π, psi0 π θ u * star (psi0 π θ v) =
      if Dcond u v then ((Theta π).card : ℂ) else 0 := by
  by_cases hD : Dcond u v
  · rw [if_pos hD, ← nsmul_one, ← Finset.sum_const]
    refine sum_congr rfl fun θ hθ => ?_
    have hs : ∑ B ∈ π.parts, θ B = 0 := by simpa [Theta] using hθ
    rw [psi0_mul_conj π θ hu hv]
    have : ∑ B ∈ π.parts, cc u v B * θ B = 0 := by
      rcases hD with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h; simp [cc]
      · subst h1; subst h2
        have : ∀ B ∈ π.parts, cc (oneStr N) (zeroStr N) B * θ B = θ B := by
          intro B hB; simp [cc, Tb_one hB, Tb_zero hB]
        rw [sum_congr rfl this, hs]
      · subst h1; subst h2
        have : ∀ B ∈ π.parts, cc (zeroStr N) (oneStr N) B * θ B = - θ B := by
          intro B hB; simp [cc, Tb_one hB, Tb_zero hB]
        rw [sum_congr rfl this, sum_neg_distrib, hs, neg_zero]
    rw [this, zeta_zero]
  · rw [if_neg hD]
    have hex : ∃ i ∈ π.parts, ∃ j ∈ π.parts, cc u v i ≠ cc u v j := by
      by_contra hcon
      push_neg at hcon
      exact hD (D_of_const hN hu hv hcon)
    obtain ⟨i, hi, j, hj, hij⟩ := hex
    rw [← char_sum_zero π.parts (cc u v) hi hj hij]
    exact sum_congr rfl fun θ _ => psi0_mul_conj π θ hu hv

end sums

section mix

variable {N : ℕ}

open scoped Classical

lemma isKProducible_of_fintype {k : ℕ} {ι : Type} [Fintype ι] (w : ι → ℝ) (ψ : ι → Vec N)
    (π : ι → QPartition N) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hn : ∀ i, ∑ z, ‖ψ i z‖ ^ 2 = 1) (hb : ∀ i, ∀ B ∈ (π i).parts, B.card ≤ k)
    (hp : ∀ i, IsProductOver (π i) (ψ i)) {σ : Op N}
    (hσ : σ = ∑ i, ((w i : ℝ) : ℂ) • pureOp (ψ i)) : IsKProducible k σ := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun j => w (e j), fun j => ψ (e j), fun j => π (e j),
    fun j => hw _, ?_, fun j => hn _, fun j => hb _, fun j => hp _, ?_⟩
  · rw [← hs]; exact Equiv.sum_comp e w
  · rw [hσ]; exact (Equiv.sum_comp e (fun i => ((w i : ℝ) : ℂ) • pureOp (ψ i))).symm

open Classical in
noncomputable def nBC (π : QPartition N) : ℕ := (univ.filter (fun z : Str N => BlockConst π z)).card

open Classical in
lemma nBC_pos (π : QPartition N) : 0 < nBC π :=
  Finset.card_pos.mpr ⟨zeroStr N, by simp [bc_zero]⟩

noncomputable def sc (π : QPartition N) : ℝ := 1 / Real.sqrt (nBC π)

lemma sc_sq (π : QPartition N) : sc π ^ 2 * nBC π = 1 := by
  have h : (0 : ℝ) < nBC π := by exact_mod_cast nBC_pos π
  unfold sc
  rw [div_pow, Real.sq_sqrt h.le]; field_simp

noncomputable def psiS (π : QPartition N) (θ : Finset (Fin N) → ZMod 4) : Vec N :=
  fun z => ((sc π : ℝ) : ℂ) * psi0 π θ z

lemma norm_psi0 (π : QPartition N) (θ) (z : Str N) :
    ‖psi0 π θ z‖ ^ 2 = if BlockConst π z then 1 else 0 := by
  classical
  by_cases h : BlockConst π z
  · rw [if_pos h, psi0_of_bc π θ h, norm_prod]
    have : ∀ B ∈ π.parts, ‖(if Tb z B then zeta (θ B) else 1)‖ = 1 := by
      intro B _; split_ifs
      · exact zeta_norm _
      · simp
    rw [prod_congr rfl this]; simp
  · rw [if_neg h, psi0_of_not_bc π θ h]; simp

lemma psiS_norm (π : QPartition N) (θ) : ∑ z, ‖psiS π θ z‖ ^ 2 = 1 := by
  classical
  have : ∀ z, ‖psiS π θ z‖ ^ 2 = sc π ^ 2 * (if BlockConst π z then 1 else 0) := by
    intro z
    unfold psiS
    rw [norm_mul, mul_pow, norm_psi0]
    simp [abs_sq]
  simp_rw [this]
  rw [← mul_sum, sum_boole]
  rw [← sc_sq π]; unfold nBC; simp

lemma psiS_prod (hN : 0 < N) (π : QPartition N) (θ) : IsProductOver π (psiS π θ) := by
  classical
  have hB0 : π.part ⟨0, hN⟩ ∈ π.parts := π.part_mem.2 (mem_univ _)
  set B0 := π.part ⟨0, hN⟩
  refine ⟨fun B b => (if B = B0 then ((sc π : ℝ) : ℂ) else 1) * phi0 (θ B) B b, fun z => ?_⟩
  rw [prod_mul_distrib, prod_ite_eq' π.parts B0 (fun _ => ((sc π : ℝ) : ℂ)), if_pos hB0]
  rfl

/-- point mass -/
noncomputable def deltaS (z : Str N) : Vec N := fun u => if u = z then 1 else 0

lemma deltaS_norm (z : Str N) : ∑ u, ‖deltaS z u‖ ^ 2 = 1 := by
  have : ∀ u, ‖deltaS z u‖ ^ 2 = if u = z then 1 else 0 := by
    intro u; unfold deltaS; split_ifs <;> simp
  simp_rw [this]
  simp

lemma deltaS_prod (π : QPartition N) (z : Str N) : IsProductOver π (deltaS z) := by
  refine ⟨fun B b => if ∀ i, b i = z i then 1 else 0, fun u => ?_⟩
  rw [prod_boole]
  unfold deltaS
  have : (∀ B ∈ π.parts, ∀ i : B, u i = z i) ↔ u = z := by
    constructor
    · intro h
      funext i
      have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
      exact h _ hm ⟨i, π.mem_part (mem_univ i)⟩
    · intro h B _ i; rw [h]
  simp only [this]

end mix

section main

variable {N k : ℕ}

open scoped Classical

noncomputable def wK (π : QPartition N) (a : ℝ) (θ : Finset (Fin N) → ZMod 4) : ℝ :=
  if θ ∈ Theta π then a * nBC π / (Theta π).card else 0

lemma star_sc_mul (r : ℝ) (p : ℂ) : star (((r : ℝ) : ℂ) * p) = ((r : ℝ) : ℂ) * star p := by
  simp [star_mul']

lemma pi_term (hN : 0 < N) (π : QPartition N) (a : ℝ) (u v : Str N) :
    ∑ θ, ((wK π a θ : ℝ) : ℂ) * (psiS π θ u * star (psiS π θ v)) =
      ((if BlockConst π u ∧ BlockConst π v ∧ Dcond u v then a else 0 : ℝ) : ℂ) := by
  by_cases hb : BlockConst π u ∧ BlockConst π v
  · obtain ⟨hu, hv⟩ := hb
    have hcard : ((Theta π).card : ℂ) ≠ 0 := by
      exact_mod_cast (Theta_card_pos π).ne'
    have hterm : ∀ θ, ((wK π a θ : ℝ) : ℂ) * (psiS π θ u * star (psiS π θ v)) =
        if θ ∈ Theta π then
          (((a * nBC π / (Theta π).card * sc π ^ 2 : ℝ)) : ℂ) *
            (psi0 π θ u * star (psi0 π θ v)) else 0 := by
      intro θ
      unfold wK psiS
      split_ifs
      · rw [star_sc_mul]; push_cast; ring
      · simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← mul_sum,
      sum_theta hN π hu hv]
    by_cases hD : Dcond u v
    · simp only [hD, and_self, if_true]
      have := sc_sq π
      push_cast
      field_simp
      have h2 : ((sc π : ℝ) : ℂ) ^ 2 * (nBC π : ℂ) = 1 := by exact_mod_cast this
      rw [if_pos ⟨hu, hv, trivial⟩]; linear_combination (a : ℂ) * h2
    · simp [hD]
  · have : ∀ θ, ((wK π a θ : ℝ) : ℂ) * (psiS π θ u * star (psiS π θ v)) = 0 := by
      intro θ
      unfold psiS
      by_cases hu : BlockConst π u
      · have hv : ¬ BlockConst π v := fun hv => hb ⟨hu, hv⟩
        simp [psi0_of_not_bc π θ hv]
      · simp [psi0_of_not_bc π θ hu]
    simp only [this, sum_const_zero]
    rw [if_neg]
    · simp
    · intro h; exact hb ⟨h.1, h.2.1⟩

end main

section main2

variable {N k : ℕ}

open scoped Classical

lemma sumK (f : QPartition N → ℝ) :
    ∑ π : {π : QPartition N // IsKPartition k π}, f π.1 =
      ∑ π ∈ (univ : Finset (QPartition N)).filter (fun π => IsKPartition k π), f π :=
  (Finset.sum_subtype ((univ : Finset (QPartition N)).filter (fun π => IsKPartition k π))
    (by simp) f).symm

lemma zero_ne_one (hN : 0 < N) : zeroStr N ≠ oneStr N := by
  intro h
  have := congrFun h ⟨0, hN⟩
  simp [zeroStr, oneStr] at this

lemma rho_entry (N : ℕ) (x : ℝ) (u v : Str N) :
    rhoWN N x u v =
      (((if (u = zeroStr N ∨ u = oneStr N) ∧ (v = zeroStr N ∨ v = oneStr N) then x / 2 else 0) +
        (if u = v then (1 - x) / 2 ^ N else 0) : ℝ) : ℂ) := by
  unfold rhoWN
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  unfold pureOp ghz
  have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have h3 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  by_cases hu : u = zeroStr N ∨ u = oneStr N <;> by_cases hv : v = zeroStr N ∨ v = oneStr N <;>
    by_cases huv : u = v <;> simp [hu, hv, huv, h3, div_eq_mul_inv, mul_comm]

lemma diag_term (c : Str N → ℝ) (u v : Str N) :
    ∑ z, ((c z : ℝ) : ℂ) * (deltaS z u * star (deltaS z v)) =
      ((if u = v then c u else 0 : ℝ) : ℂ) := by
  by_cases huv : u = v
  · subst huv
    rw [sum_eq_single u]
    · simp [deltaS]
    · intro z _ hz; simp [deltaS, hz.symm]
    · simp
  · rw [if_neg huv]
    push_cast
    apply sum_eq_zero
    intro z _
    by_cases hz : u = z
    · subst hz; simp [deltaS]; intro h; exact absurd h.symm huv
    · simp [deltaS, hz]

end main2

section final

variable {N k : ℕ}

open scoped Classical

lemma bc_iff_cutIn (hN0 : 0 < N) (π : QPartition N) (z : Str N) :
    BlockConst π z ↔ CutIn π ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩)) := by
  set A := (univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩) with hA
  have hmem : ∀ i, i ∈ A ↔ z i ≠ z ⟨0, hN0⟩ := fun i => by simp [hA]
  constructor
  · intro hc B hB
    obtain ⟨i0, hi0⟩ := π.nonempty_of_mem_parts hB
    by_cases hz : z i0 = z ⟨0, hN0⟩
    · right
      rw [Finset.disjoint_left]
      intro j hj hjA
      rw [hmem] at hjA
      exact hjA (by rw [hc B hB j hj i0 hi0]; exact hz)
    · left
      intro j hj
      rw [hmem]
      rw [hc B hB j hj i0 hi0]; exact hz
  · intro hc B hB i hi j hj
    rcases hc B hB with hsub | hdis
    · have h1 := (hmem i).1 (hsub hi)
      have h2 := (hmem j).1 (hsub hj)
      cases hzi : z i <;> cases hzj : z j <;> cases hz0 : z ⟨0, hN0⟩ <;> simp_all
    · have h1 : i ∉ A := Finset.disjoint_left.1 hdis hi
      have h2 : j ∉ A := Finset.disjoint_left.1 hdis hj
      rw [hmem] at h1 h2
      push_neg at h1 h2
      rw [h1, h2]

lemma cutRep_of_nonconst (hN0 : 0 < N) (z : Str N) (hz0 : z ≠ zeroStr N) (hz1 : z ≠ oneStr N) :
    ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩)) ∈ cutReps N := by
  unfold cutReps
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have hall : ∀ i, z i = z ⟨0, hN0⟩ := fun i => by simpa using hne (mem_univ i)
    cases hc : z ⟨0, hN0⟩
    · apply hz0; funext i; rw [hall i, hc]; rfl
    · apply hz1; funext i; rw [hall i, hc]; rfl
  · intro i hi
    have : i = ⟨0, hN0⟩ := Fin.ext hi
    subst this
    simp


lemma pack_sum (hN0 : 0 < N) (β : QPartition N → ℝ) (a : ℝ) (z : Str N) :
    ∑ π : {π : QPartition N // IsKPartition k π}, (if BlockConst π.1 z then a * β π.1 else 0) =
      a * ∑ π ∈ (univ : Finset (QPartition N)).filter
        (fun π => IsKPartition k π ∧
          CutIn π ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩))), β π := by
  have h1 : ∀ π : {π : QPartition N // IsKPartition k π},
      (if BlockConst π.1 z then a * β π.1 else 0) =
        a * (if CutIn π.1 ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩))
          then β π.1 else 0) := by
    intro π
    by_cases h : BlockConst π.1 z
    · rw [if_pos h, if_pos ((bc_iff_cutIn hN0 π.1 z).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((bc_iff_cutIn hN0 π.1 z).2 h'))]; simp
  simp_rw [h1]
  rw [← mul_sum]
  congr 1
  rw [sumK (fun π => if CutIn π ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩))
    then β π else 0)]
  rw [← Finset.sum_filter, Finset.filter_filter]

theorem lemma4_main (hN : 2 ≤ N) {β : QPartition N → ℝ} (hβ : IsPacking N k β)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (h : 2 ^ (N - 1) * x / (1 - x) ≤ packVal N k β) (hk1 : 1 ≤ k) :
    IsKProducible k (rhoWN N x) := by
  have hN0 : 0 < N := by omega
  set V := packVal N k β with hV
  have hVsum : ∑ π : {π : QPartition N // IsKPartition k π}, β π.1 = V := by
    rw [sumK]; rfl
  have hV0 : 0 ≤ V := by rw [← hVsum]; exact sum_nonneg fun π _ => hβ.1 _
  have h1x : 0 < 1 - x := by linarith
  have hpow : (0 : ℝ) < 2 ^ N := by positivity
  have hxV : x = 0 ∨ 0 < V := by
    rcases hx0.eq_or_lt with h0 | h0
    · left; exact h0.symm
    · right
      have : 0 < 2 ^ (N - 1) * x / (1 - x) := by positivity
      linarith
  set al : QPartition N → ℝ := fun π => x / (2 * V) * β π with hal
  have hal0 : ∀ π, 0 ≤ al π := fun π => by
    have := hβ.1 π
    exact mul_nonneg (div_nonneg hx0 (by linarith)) this
  have hsumal : ∑ π : {π : QPartition N // IsKPartition k π}, al π.1 = x / 2 := by
    simp only [hal]; rw [← mul_sum, hVsum]
    rcases hxV with h0 | h0
    · simp [h0]
    · field_simp
  have hcoef : x / (2 * V) ≤ (1 - x) / 2 ^ N := by
    rcases hxV with h0 | h0
    · simp [h0]
    · rw [div_le_div_iff₀ (by positivity) hpow]
      have h' : 2 ^ (N - 1) * x ≤ V * (1 - x) := (div_le_iff₀ h1x).mp h
      have : (2 : ℝ) ^ N = 2 * 2 ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; nlinarith
  set cd : Str N → ℝ := fun z =>
    if z = zeroStr N ∨ z = oneStr N then (1 - x) / 2 ^ N else
      (1 - x) / 2 ^ N - ∑ π : {π : QPartition N // IsKPartition k π},
        (if BlockConst π.1 z then al π.1 else 0) with hcd
  have hcd0 : ∀ z, 0 ≤ cd z := by
    intro z
    simp only [hcd]
    split_ifs with hz
    · positivity
    · push_neg at hz
      have hpk := pack_sum (k := k) hN0 β (x / (2 * V)) z
      have hpack := hβ.2 _ (cutRep_of_nonconst hN0 z hz.1 hz.2)
      have hnn : 0 ≤ x / (2 * V) := div_nonneg hx0 (by linarith)
      have : ∑ π : {π : QPartition N // IsKPartition k π},
          (if BlockConst π.1 z then al π.1 else 0) ≤ x / (2 * V) := by
        calc _ = ∑ π : {π : QPartition N // IsKPartition k π},
              (if BlockConst π.1 z then x / (2 * V) * β π.1 else 0) := rfl
          _ = _ := hpk
          _ ≤ x / (2 * V) * 1 := mul_le_mul_of_nonneg_left (by convert hpack) hnn
          _ = _ := mul_one _
      linarith
  -- the mixture
  let ι := ({π : QPartition N // IsKPartition k π} × (Finset (Fin N) → ZMod 4)) ⊕ Str N
  let w : ι → ℝ := Sum.elim (fun p => wK p.1.1 (al p.1.1) p.2) cd
  let ψ : ι → Vec N := Sum.elim (fun p => psiS p.1.1 p.2) deltaS
  let πf : ι → QPartition N := Sum.elim (fun p => p.1.1) (fun _ => ⊥)
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    rcases i with p | z
    · show 0 ≤ wK p.1.1 (al p.1.1) p.2
      unfold wK
      split_ifs
      · exact div_nonneg (mul_nonneg (hal0 _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      · exact le_refl _
    · exact hcd0 z
  -- real identity
  have hreal : ∀ u v : Str N,
      ∑ π : {π : QPartition N // IsKPartition k π},
        (if BlockConst π.1 u ∧ BlockConst π.1 v ∧ Dcond u v then al π.1 else 0) +
        (if u = v then cd u else 0) =
      (if (u = zeroStr N ∨ u = oneStr N) ∧ (v = zeroStr N ∨ v = oneStr N) then x / 2 else 0) +
        (if u = v then (1 - x) / 2 ^ N else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have hD : Dcond u u := Or.inl rfl
      simp only [hD, and_true, if_true, and_self]
      by_cases h01 : u = zeroStr N ∨ u = oneStr N
      · have hbc : ∀ π : QPartition N, BlockConst π u := by
          intro π; rcases h01 with h | h <;> subst h
          · exact bc_zero π
          · exact bc_one π
        simp only [hbc, if_true, hsumal, hcd, h01, and_self]
      · simp only [hcd, h01, and_self, if_false, if_true]; ring
    · simp only [huv, if_false, add_zero]
      by_cases h01 : (u = zeroStr N ∨ u = oneStr N) ∧ (v = zeroStr N ∨ v = oneStr N)
      · have hD : Dcond u v := by
          rcases h01 with ⟨h1 | h1, h2 | h2⟩
          · exact absurd (h1.trans h2.symm) huv
          · right; right; exact ⟨h1, h2⟩
          · right; left; exact ⟨h1, h2⟩
          · exact absurd (h1.trans h2.symm) huv
        have hbc : ∀ π : QPartition N, BlockConst π u ∧ BlockConst π v := by
          intro π
          rcases h01 with ⟨h1 | h1, h2 | h2⟩ <;> subst h1 <;> subst h2 <;>
            exact ⟨by first | exact bc_zero π | exact bc_one π,
              by first | exact bc_zero π | exact bc_one π⟩
        simp only [hbc, hD, and_self, if_true, hsumal, h01]
      · have : ∀ π : {π : QPartition N // IsKPartition k π},
            (if BlockConst π.1 u ∧ BlockConst π.1 v ∧ Dcond u v then al π.1 else 0) = 0 := by
          intro π
          rw [if_neg]
          rintro ⟨_, _, hD⟩
          apply h01
          rcases hD with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h huv
          · exact ⟨Or.inr h1, Or.inl h2⟩
          · exact ⟨Or.inl h1, Or.inr h2⟩
        simp only [this, sum_const_zero, if_neg h01]
  have hent : ∀ u v : Str N,
      ∑ i, ((w i : ℝ) : ℂ) * (ψ i u * star (ψ i v)) = rhoWN N x u v := by
    intro u v
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [w, ψ, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∀ π : {π : QPartition N // IsKPartition k π},
        ∑ θ, ((wK π.1 (al π.1) θ : ℝ) : ℂ) * (psiS π.1 θ u * star (psiS π.1 θ v)) =
          ((if BlockConst π.1 u ∧ BlockConst π.1 v ∧ Dcond u v then al π.1 else 0 : ℝ) : ℂ) :=
      fun π => pi_term hN0 π.1 (al π.1) u v
    simp only [h1]
    rw [diag_term cd u v, rho_entry, ← Complex.ofReal_sum, ← Complex.ofReal_add, hreal]
  have hψn : ∀ i, ∑ z, ‖ψ i z‖ ^ 2 = 1 := by
    intro i
    rcases i with p | z
    · exact psiS_norm p.1.1 p.2
    · exact deltaS_norm z
  have hψ1 : ∀ i, ∑ u, ψ i u * star (ψ i u) = 1 := by
    intro i
    have : ∀ u, ψ i u * star (ψ i u) = ((‖ψ i u‖ ^ 2 : ℝ) : ℂ) := by
      intro u
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [this]
    rw [← Complex.ofReal_sum, hψn i]; simp
  have hsum : ∑ i, w i = 1 := by
    have h1 : ((∑ i, w i : ℝ) : ℂ) = ∑ u, rhoWN N x u u := by
      rw [Complex.ofReal_sum]
      calc ∑ i, ((w i : ℝ) : ℂ) = ∑ i, ((w i : ℝ) : ℂ) * ∑ u, ψ i u * star (ψ i u) := by
            exact sum_congr rfl fun i _ => by rw [hψ1 i, mul_one]
        _ = ∑ i, ∑ u, ((w i : ℝ) : ℂ) * (ψ i u * star (ψ i u)) := by simp_rw [mul_sum]
        _ = ∑ u, ∑ i, ((w i : ℝ) : ℂ) * (ψ i u * star (ψ i u)) := sum_comm
        _ = _ := sum_congr rfl fun u _ => hent u u
    have h2 : ∑ u : Str N, ((if (u = zeroStr N ∨ u = oneStr N) ∧ (u = zeroStr N ∨ u = oneStr N)
        then x / 2 else 0) + (if u = u then (1 - x) / 2 ^ N else 0)) = 1 := by
      simp only [and_self, if_true, sum_add_distrib]
      have hne := zero_ne_one hN0
      have : ∀ u : Str N, (if u = zeroStr N ∨ u = oneStr N then x / 2 else 0) =
          (if u = zeroStr N then x / 2 else 0) + (if u = oneStr N then x / 2 else 0) := by
        intro u
        by_cases h0 : u = zeroStr N
        · subst h0; simp [hne]
        · by_cases h1 : u = oneStr N
          · subst h1; simp [hne.symm]
          · simp [h0, h1]
      simp_rw [this]
      rw [sum_add_distrib]
      simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ]
      simp [Fintype.card_fun]
      field_simp
      ring
    have h3 : ((∑ i, w i : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [h1, ← h2, Complex.ofReal_sum]
      exact sum_congr rfl fun u _ => rho_entry N x u u
    exact_mod_cast h3
  refine isKProducible_of_fintype (ι := ι) w ψ πf hw0 hsum hψn ?_ ?_ ?_
  · intro i
    rcases i with p | z
    · exact p.1.2.2
    · intro B hB
      obtain ⟨a, _, rfl⟩ := Finpartition.mem_bot_iff.1 hB
      simpa using hk1
  · intro i
    rcases i with p | z
    · exact psiS_prod hN0 p.1.1 p.2
    · exact deltaS_prod _ z
  · ext u v
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, pureOp]
    exact (hent u v).symm

end final

section lp

variable {N k : ℕ}

open scoped Classical

lemma exists_cut (hN0 : 0 < N) (π : QPartition N) (h : 2 ≤ π.parts.card) :
    ∃ A ∈ cutReps N, CutIn π A := by
  obtain ⟨B1, hB1, B2, hB2, hne⟩ := Finset.one_lt_card.1 h
  let i0 : Fin N := ⟨0, hN0⟩
  have : ∃ B ∈ π.parts, i0 ∉ B := by
    by_cases h1 : i0 ∈ B1
    · refine ⟨B2, hB2, fun h2 => ?_⟩
      exact Finset.disjoint_left.1 (π.disjoint hB1 hB2 hne) h1 h2
    · exact ⟨B1, hB1, h1⟩
  obtain ⟨B, hB, hi0⟩ := this
  refine ⟨B, ?_, ?_⟩
  · unfold cutReps
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨π.nonempty_of_mem_parts hB, fun i hi => ?_⟩
    have : i = i0 := Fin.ext hi
    subst this; exact hi0
  · intro B' hB'
    by_cases hBB : B' = B
    · left; rw [hBB]
    · right; exact π.disjoint hB' hB hBB

/-- extension of a cut function -/
noncomputable def extJ (x : {A : Finset (Fin N) // A ∈ cutReps N} → ℝ) (A : Finset (Fin N)) : ℝ :=
  if h : A ∈ cutReps N then x ⟨A, h⟩ else 0

lemma extJ_sum (x : {A : Finset (Fin N) // A ∈ cutReps N} → ℝ) :
    ∑ A ∈ cutReps N, extJ x A = ∑ A, x A := by
  rw [← Finset.sum_coe_sort (cutReps N) (extJ x)]
  refine sum_congr rfl fun A _ => ?_
  simp [extJ, A.2]

lemma extJ_sum_filter (x : {A : Finset (Fin N) // A ∈ cutReps N} → ℝ) (π : QPartition N) :
    ∑ A ∈ (cutReps N).filter (fun A => CutIn π A), extJ x A =
      ∑ A : {A : Finset (Fin N) // A ∈ cutReps N}, (if CutIn π A.1 then x A else 0) := by
  rw [Finset.sum_filter, ← Finset.sum_coe_sort (cutReps N)
    (fun A => if CutIn π A then extJ x A else 0)]
  refine sum_congr rfl fun A _ => ?_
  simp [extJ, A.2]

/-- extension of a partition function -/
noncomputable def extV (x : {π : QPartition N // IsKPartition k π} → ℝ) (π : QPartition N) : ℝ :=
  if h : IsKPartition k π then x ⟨π, h⟩ else 0

lemma extV_pack (x : {π : QPartition N // IsKPartition k π} → ℝ) :
    packVal N k (extV x) = ∑ π, x π := by
  unfold packVal
  rw [← sumK (k := k) (extV x)]
  refine sum_congr rfl fun π _ => ?_
  simp [extV, π.2]

lemma extV_sum_filter (x : {π : QPartition N // IsKPartition k π} → ℝ) (A : Finset (Fin N)) :
    ∑ π ∈ (univ : Finset (QPartition N)).filter (fun π => IsKPartition k π ∧ CutIn π A),
        extV x π =
      ∑ π : {π : QPartition N // IsKPartition k π}, (if CutIn π.1 A then x π else 0) := by
  have : ∑ π ∈ (univ : Finset (QPartition N)).filter (fun π => IsKPartition k π ∧ CutIn π A),
        extV x π =
      ∑ π ∈ (univ : Finset (QPartition N)).filter (fun π => IsKPartition k π),
        (if CutIn π A then extV x π else 0) := by
    simp only [Finset.sum_filter]
    refine sum_congr rfl fun π _ => ?_
    by_cases h1 : IsKPartition k π <;> by_cases h2 : CutIn π A <;> simp [h1, h2]
  rw [this, ← sumK (k := k) (fun π => if CutIn π A then extV x π else 0)]
  refine sum_congr rfl fun π _ => ?_
  simp [extV, π.2]

lemma packing_ext (x : {π : QPartition N // IsKPartition k π} → ℝ) (hx : ∀ π, 0 ≤ x π)
    (hA : ∀ A ∈ cutReps N, ∑ π : {π : QPartition N // IsKPartition k π},
      (if CutIn π.1 A then x π else 0) ≤ 1) : IsPacking N k (extV x) := by
  refine ⟨fun π => ?_, fun A hAm => ?_⟩
  · unfold extV; split_ifs
    · exact hx _
    · exact le_rfl
  · rw [extV_sum_filter]; exact hA A hAm

lemma covering_ext (x : {A : Finset (Fin N) // A ∈ cutReps N} → ℝ) (hx : ∀ A, 0 ≤ x A)
    (hπ : ∀ π : QPartition N, IsKPartition k π →
      1 ≤ ∑ A : {A : Finset (Fin N) // A ∈ cutReps N}, (if CutIn π A.1 then x A else 0)) :
    IsCovering N k (extJ x) := by
  refine ⟨fun A => ?_, fun π hπk => ?_⟩
  · unfold extJ; split_ifs
    · exact hx _
    · exact le_rfl
  · rw [extJ_sum_filter]; exact hπ π hπk

lemma weak_duality {β : QPartition N → ℝ} (hβ : IsPacking N k β) {y : Finset (Fin N) → ℝ}
    (hy : IsCovering N k y) : packVal N k β ≤ covVal N y := by
  unfold packVal covVal
  set K := (univ : Finset (QPartition N)).filter (fun π => IsKPartition k π) with hK
  calc ∑ π ∈ K, β π
      ≤ ∑ π ∈ K, β π * ∑ A ∈ (cutReps N).filter (fun A => CutIn π A), y A := by
        refine sum_le_sum fun π hπ => ?_
        have hπk : IsKPartition k π := by simpa [hK] using hπ
        have := hy.2 π hπk
        have h0 := hβ.1 π
        nlinarith
    _ = ∑ π ∈ K, ∑ A ∈ cutReps N, (if CutIn π A then β π * y A else 0) := by
        refine sum_congr rfl fun π _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
    _ = ∑ A ∈ cutReps N, ∑ π ∈ K, (if CutIn π A then β π * y A else 0) := sum_comm
    _ ≤ ∑ A ∈ cutReps N, y A := by
        refine sum_le_sum fun A hA => ?_
        have h1 : ∑ π ∈ K, (if CutIn π A then β π * y A else 0) =
            y A * ∑ π ∈ (univ : Finset (QPartition N)).filter
              (fun π => IsKPartition k π ∧ CutIn π A), β π := by
          simp only [hK, Finset.sum_filter, Finset.mul_sum]
          refine sum_congr rfl fun π _ => ?_
          by_cases h1 : IsKPartition k π <;> by_cases h2 : CutIn π A <;> simp [h1, h2, mul_comm]
        rw [h1]
        have := hβ.2 A hA
        have h0 := hy.1 A
        nlinarith

lemma covering_one (hN0 : 0 < N) : IsCovering N k (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun π hπ => ?_⟩
  obtain ⟨A, hA, hAπ⟩ := exists_cut hN0 π hπ.1
  have : 1 ≤ ((cutReps N).filter (fun A => CutIn π A)).card :=
    Finset.card_pos.2 ⟨A, by simp [hA, hAπ]⟩
  simpa using this

lemma covVal_nonneg {y : Finset (Fin N) → ℝ} (hy : IsCovering N k y) : 0 ≤ covVal N y :=
  sum_nonneg fun A _ => hy.1 A

lemma Ystar_le (hN0 : 0 < N) {y : Finset (Fin N) → ℝ} (hy : IsCovering N k y) :
    Ystar N k ≤ covVal N y := by
  unfold Ystar
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨y', hy', rfl⟩; exact covVal_nonneg hy'⟩
  · exact ⟨y, hy, rfl⟩

lemma le_Ystar (hN0 : 0 < N) {β : QPartition N → ℝ} (hβ : IsPacking N k β) :
    packVal N k β ≤ Ystar N k := by
  unfold Ystar
  apply le_csInf
  · exact ⟨_, _, covering_one hN0, rfl⟩
  · rintro _ ⟨y', hy', rfl⟩; exact weak_duality hβ hy'


lemma cut_count (π : QPartition N) :
    ∑ A ∈ (cutReps N).filter (fun A => CutIn π A), (1 : ℝ) =
      ∑ A : {A : Finset (Fin N) // A ∈ cutReps N}, (if CutIn π A.1 then (1 : ℝ) else 0) := by
  rw [Finset.sum_filter, ← Finset.sum_coe_sort (cutReps N) (fun A => if CutIn π A then (1 : ℝ) else 0)]

lemma lp_packing (hN0 : 0 < N) : ∃ β, IsPacking N k β ∧ packVal N k β = Ystar N k := by
  have hF := ChvatalPolytopes.Perfect.farkas_P
    (V := {A : Finset (Fin N) // A ∈ cutReps N}) (J := {π : QPartition N // IsKPartition k π})
    (fun π A => -(if CutIn π.1 A.1 then (1 : ℝ) else 0)) (fun _ => -1) (fun _ => 1)
    ⟨fun _ => zero_le_one, fun π => by
      have h1 := (covering_one (k := k) hN0).2 π.1 π.2
      rw [cut_count] at h1
      simp only [mul_one, Finset.sum_neg_distrib]
      linarith⟩
    (fun _ => -1) (-Ystar N k) (by
      intro x hx0 hxb
      have hcov := covering_ext (k := k) x hx0 (fun π hπ => by
        have := hxb ⟨π, hπ⟩
        simp only [neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul] at this
        linarith)
      have h1 := Ystar_le hN0 hcov
      rw [covVal, extJ_sum] at h1
      simp only [neg_mul, one_mul, Finset.sum_neg_distrib]
      linarith)
  obtain ⟨lam, hl0, hc, hb⟩ := hF
  have hpack := packing_ext (k := k) lam hl0 (fun A hA => by
    have := hc ⟨A, hA⟩
    simp only [mul_neg, Finset.sum_neg_distrib, mul_ite, mul_one, mul_zero] at this
    linarith)
  refine ⟨extV lam, hpack, le_antisymm (le_Ystar hN0 hpack) ?_⟩
  rw [extV_pack]
  simp only [mul_neg, mul_one, Finset.sum_neg_distrib] at hb
  linarith

lemma lp_covering (hN0 : 0 < N) : ∃ y, IsCovering N k y ∧ covVal N y = Ystar N k := by
  have hF := ChvatalPolytopes.Perfect.farkas_P
    (V := {π : QPartition N // IsKPartition k π}) (J := {A : Finset (Fin N) // A ∈ cutReps N})
    (fun A π => if CutIn π.1 A.1 then (1 : ℝ) else 0) (fun _ => 1) (fun _ => 0)
    ⟨fun _ => le_rfl, fun A => by simp⟩
    (fun _ => 1) (Ystar N k) (by
      intro x hx0 hxb
      have hpack := packing_ext (k := k) x hx0 (fun A hA => by
        have := hxb ⟨A, hA⟩
        simpa [ite_mul] using this)
      have := le_Ystar hN0 hpack
      rw [extV_pack] at this
      simpa using this)
  obtain ⟨lam, hl0, hc, hb⟩ := hF
  have hcov := covering_ext (k := k) lam hl0 (fun π hπ => by
    have := hc ⟨π, hπ⟩
    simpa [mul_ite] using this)
  refine ⟨extJ lam, hcov, le_antisymm ?_ (Ystar_le hN0 hcov)⟩
  rw [covVal, extJ_sum]
  simpa using hb


lemma kpart_of_blocks (hN0 : 0 < N) (hkN : k < N) (π : QPartition N)
    (hb : ∀ B ∈ π.parts, B.card ≤ k) : IsKPartition k π := by
  refine ⟨?_, hb⟩
  by_contra hlt
  push_neg at hlt
  have hle : π.parts.card ≤ 1 := by omega
  let i0 : Fin N := ⟨0, hN0⟩
  have hB0 : π.part i0 ∈ π.parts := π.part_mem.2 (mem_univ _)
  have hall : ∀ i, i ∈ π.part i0 := by
    intro i
    have hm : π.part i ∈ π.parts := π.part_mem.2 (mem_univ _)
    have : π.part i = π.part i0 := Finset.card_le_one.1 hle _ hm _ hB0
    rw [← this]; exact π.mem_part (mem_univ i)
  have : π.part i0 = univ := Finset.eq_univ_of_forall hall
  have h1 := hb _ hB0
  rw [this, Finset.card_univ, Fintype.card_fin] at h1
  omega

lemma cutStr_zero {A : Finset (Fin N)} (hA : A ∈ cutReps N) : cutStr A ≠ zeroStr N ∧
    cutStr A ≠ oneStr N ∧ flipStr (cutStr A) ≠ zeroStr N ∧ flipStr (cutStr A) ≠ oneStr N := by
  unfold cutReps at hA
  simp only [mem_filter, mem_univ, true_and] at hA
  obtain ⟨⟨a, ha⟩, h0⟩ := hA
  have hne : ∀ i : Fin N, i.val = 0 → i ∉ A := h0
  have hz : 0 < N := Fin.pos a
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, hz⟩
    simp [cutStr, zeroStr, hne ⟨0, hz⟩ rfl] at this
  · intro h
    have := congrFun h a
    simp [cutStr, oneStr, ha] at this
  · intro h
    have := congrFun h a
    simp [cutStr, flipStr, zeroStr, ha] at this
  · intro h
    have := congrFun h ⟨0, hz⟩
    simp [cutStr, flipStr, oneStr, hne ⟨0, hz⟩ rfl] at this

lemma prod_swap {π : QPartition N} {ψ : Vec N} (hp : IsProductOver π ψ) {A : Finset (Fin N)}
    (hA : CutIn π A) : ψ (zeroStr N) * ψ (oneStr N) = ψ (cutStr A) * ψ (flipStr (cutStr A)) := by
  obtain ⟨φ, hφ⟩ := hp
  rw [hφ, hφ, hφ, hφ, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun B hB => ?_
  rcases hA B hB with hsub | hdis
  · have e1 : (fun i : B => zeroStr N i) = (fun i : B => cutStr A i) := by
      funext i; simp [zeroStr, cutStr, hsub i.2]
    have e2 : (fun i : B => oneStr N i) = (fun i : B => flipStr (cutStr A) i) := by
      funext i; simp [oneStr, flipStr, cutStr, hsub i.2]
    rw [e1, e2]
  · have e1 : (fun i : B => zeroStr N i) = (fun i : B => flipStr (cutStr A) i) := by
      funext i
      have : i.1 ∉ A := Finset.disjoint_left.1 hdis i.2
      simp [zeroStr, flipStr, cutStr, this]
    have e2 : (fun i : B => oneStr N i) = (fun i : B => cutStr A i) := by
      funext i
      have : i.1 ∉ A := Finset.disjoint_left.1 hdis i.2
      simp [oneStr, cutStr, this]
    rw [e1, e2, mul_comm]

lemma coh_bound (hN0 : 0 < N) (hkN : k < N) {y : Finset (Fin N) → ℝ} (hy : IsCovering N k y)
    {π : QPartition N} (hb : ∀ B ∈ π.parts, B.card ≤ k) {ψ : Vec N} (hp : IsProductOver π ψ) :
    ‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖ ≤
      ∑ A ∈ cutReps N, y A * ((‖ψ (cutStr A)‖ ^ 2 + ‖ψ (flipStr (cutStr A))‖ ^ 2) / 2) := by
  have hkp := kpart_of_blocks hN0 hkN π hb
  have hcov := hy.2 π hkp
  set F := (cutReps N).filter (fun A => CutIn π A) with hF
  set P := ‖ψ (zeroStr N)‖ * ‖ψ (oneStr N)‖ with hP
  have hP0 : 0 ≤ P := by positivity
  calc P ≤ P * ∑ A ∈ F, y A := by nlinarith
    _ = ∑ A ∈ F, y A * P := by rw [mul_sum]; exact sum_congr rfl fun A _ => mul_comm _ _
    _ ≤ ∑ A ∈ F, y A * ((‖ψ (cutStr A)‖ ^ 2 + ‖ψ (flipStr (cutStr A))‖ ^ 2) / 2) := by
        refine sum_le_sum fun A hA => ?_
        have hAc : CutIn π A := (mem_filter.1 hA).2
        have h1 : P = ‖ψ (cutStr A)‖ * ‖ψ (flipStr (cutStr A))‖ := by
          rw [hP, ← norm_mul, ← norm_mul, prod_swap hp hAc]
        have h2 : ‖ψ (cutStr A)‖ * ‖ψ (flipStr (cutStr A))‖ ≤
            (‖ψ (cutStr A)‖ ^ 2 + ‖ψ (flipStr (cutStr A))‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖ψ (cutStr A)‖ - ‖ψ (flipStr (cutStr A))‖)]
        exact mul_le_mul_of_nonneg_left (h1 ▸ h2) (hy.1 A)
    _ ≤ ∑ A ∈ cutReps N, y A * ((‖ψ (cutStr A)‖ ^ 2 + ‖ψ (flipStr (cutStr A))‖ ^ 2) / 2) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro A _ _
        exact mul_nonneg (hy.1 A) (by positivity)


lemma necessity (hN : 2 ≤ N) (hkN : k < N) {x : ℝ} (hx0 : 0 ≤ x)
    (hprod : IsKProducible k (rhoWN N x)) : x ≤ xstar N k := by
  have hN0 : 0 < N := by omega
  obtain ⟨y, hy, hyv⟩ := lp_covering (k := k) hN0
  obtain ⟨n, w, ψ, π, hw, hs, hn, hb, hp, hρ⟩ := hprod
  have hent : ∀ u v, rhoWN N x u v = ∑ j, ((w j : ℝ) : ℂ) * (ψ j u * star (ψ j v)) := by
    intro u v
    rw [hρ, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    simp [pureOp]
  have hmul : ∀ j z, ψ j z * star (ψ j z) = ((‖ψ j z‖ ^ 2 : ℝ) : ℂ) := by
    intro j z
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hdiag : ∀ z : Str N, z ≠ zeroStr N → z ≠ oneStr N →
      ∑ j, w j * ‖ψ j z‖ ^ 2 = (1 - x) / 2 ^ N := by
    intro z h0 h1
    have h := hent z z
    rw [rho_entry] at h
    simp only [hmul] at h
    have h2 := Complex.ofReal_injective
      (h.trans (by push_cast; rfl) : _ = (((∑ j, w j * ‖ψ j z‖ ^ 2 : ℝ)) : ℂ))
    rw [← h2]
    simp [h0, h1]
  have hcoh : x / 2 ≤ ∑ j, w j * (‖ψ j (zeroStr N)‖ * ‖ψ j (oneStr N)‖) := by
    have h := hent (zeroStr N) (oneStr N)
    rw [rho_entry] at h
    have hne := zero_ne_one hN0
    simp only [true_or, or_true, and_self, if_true, hne, if_false, add_zero] at h
    have h2 : ‖((x / 2 : ℝ) : ℂ)‖ = x / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [← h2, h]
    calc ‖∑ j, ((w j : ℝ) : ℂ) * (ψ j (zeroStr N) * star (ψ j (oneStr N)))‖
        ≤ ∑ j, ‖((w j : ℝ) : ℂ) * (ψ j (zeroStr N) * star (ψ j (oneStr N)))‖ := norm_sum_le _ _
      _ = ∑ j, w j * (‖ψ j (zeroStr N)‖ * ‖ψ j (oneStr N)‖) := by
          refine sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hw j)]
  have hmain : x / 2 ≤ covVal N y * ((1 - x) / 2 ^ N) := by
    calc x / 2 ≤ ∑ j, w j * (‖ψ j (zeroStr N)‖ * ‖ψ j (oneStr N)‖) := hcoh
      _ ≤ ∑ j, w j * ∑ A ∈ cutReps N, y A *
            ((‖ψ j (cutStr A)‖ ^ 2 + ‖ψ j (flipStr (cutStr A))‖ ^ 2) / 2) := by
          refine sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (coh_bound hN0 hkN hy (hb j) (hp j)) (hw j)
      _ = ∑ A ∈ cutReps N, y A * ∑ j, w j *
            ((‖ψ j (cutStr A)‖ ^ 2 + ‖ψ j (flipStr (cutStr A))‖ ^ 2) / 2) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun A _ => ?_
          refine sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ A ∈ cutReps N, y A * ((1 - x) / 2 ^ N) := by
          refine sum_congr rfl fun A hA => ?_
          obtain ⟨c1, c2, c3, c4⟩ := cutStr_zero hA
          have e1 := hdiag _ c1 c2
          have e2 := hdiag _ c3 c4
          congr 1
          have : ∑ j, w j * ((‖ψ j (cutStr A)‖ ^ 2 + ‖ψ j (flipStr (cutStr A))‖ ^ 2) / 2) =
              (∑ j, w j * ‖ψ j (cutStr A)‖ ^ 2 + ∑ j, w j * ‖ψ j (flipStr (cutStr A))‖ ^ 2) / 2 := by
            rw [← sum_add_distrib, sum_div]
            refine sum_congr rfl fun j _ => ?_
            ring
          rw [this, e1, e2]; ring
      _ = covVal N y * ((1 - x) / 2 ^ N) := by rw [covVal, sum_mul]
  rw [hyv] at hmain
  have hY0 : 0 ≤ Ystar N k := by rw [← hyv]; exact covVal_nonneg hy
  have hpow : (0 : ℝ) < 2 ^ N := by positivity
  unfold xstar
  rw [le_div_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_right hmain hpow.le
  rw [mul_assoc, div_mul_cancel₀ _ hpow.ne'] at h3
  nlinarith


theorem thm1_main (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    IsKProducible k (rhoWN N x) ↔ x ≤ xstar N k := by
  have hN0 : 0 < N := by omega
  constructor
  · exact necessity hN hkN hx0
  · intro hx
    obtain ⟨y, hy, hyv⟩ := lp_covering (k := k) hN0
    obtain ⟨β, hβ, hβv⟩ := lp_packing (k := k) hN0
    have hY0 : 0 ≤ Ystar N k := by rw [← hyv]; exact covVal_nonneg hy
    have hpow : (0 : ℝ) < 2 ^ N := by positivity
    unfold xstar at hx
    rw [le_div_iff₀ (by positivity)] at hx
    have hx1' : x < 1 := by
      by_contra hcon
      push_neg at hcon
      have : x = 1 := le_antisymm hx1 hcon
      subst this
      nlinarith
    have h1x : 0 < 1 - x := by linarith
    refine lemma4_main hN hβ hx0 hx1' ?_ hk1
    rw [hβv, div_le_iff₀ h1x]
    have : (2 : ℝ) ^ N = 2 * 2 ^ (N - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this] at hx
    nlinarith

end lp
end Lyu2026GHZDepth

open Lyu2026GHZDepth

theorem solution {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : IsKProducible k (rhoWN N x) ↔ x ≤ xstar N k :=
  thm1_main hN hk1 hkN hx0 hx1
