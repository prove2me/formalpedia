-- Prove2me | solution 1 for ExecCompLP.Consistency.claimB_extremePoints_iff
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:06:21.151629+00:00
-- url     : https://prove2.me/submissions/20d34641-c081-4973-b048-924d13e2a64a

import Mathlib
import Definitions.hex_3c.hex_9d.Def_ExecCompLP_Consistency_Setting

open ExecCompLP.Consistency Finset

namespace ExecLPSolB

variable {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)

lemma augSum (D : Fin n ⊕ Fin m → ℝ) :
    (∑ k, D k • augCol X k) = fun i => ∑ j, X i j * D (Sum.inl j) - D (Sum.inr i) := by
  funext i
  simp [Fintype.sum_sum_type, augCol, Finset.sum_apply, Pi.smul_apply, mul_comm]
  ring

open Classical in
lemma sub_to_univ (P : Fin n ⊕ Fin m → Prop) (f : Fin n ⊕ Fin m → (Fin m → ℝ))
    (G : Fin n ⊕ Fin m → ℝ) (hG : ∀ k, ¬ P k → G k = 0) :
    (∑ k : {k // P k}, G k.1 • f k.1) = ∑ k, G k • f k := by
  rw [← Finset.sum_subtype (univ.filter P) (by simp) (fun k => G k • f k)]
  rw [Finset.sum_filter_of_ne]
  intro k _ h
  by_contra hk
  exact h (by rw [hG k hk, zero_smul])

end ExecLPSolB

open ExecLPSolB in
open Classical in
theorem solution {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (a : Fin n → ℝ) :
    a ∈ Set.extremePoints ℝ (feasibleSet X b) ↔
      a ∈ feasibleSet X b ∧
        LinearIndependent ℝ (fun k : {k // posSupp X b a k} => augCol X k.1) := by
  rw [mem_extremePoints]
  constructor
  · rintro ⟨hF, hext⟩
    refine ⟨hF, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg k0
    by_contra hk0
    set G : Fin n ⊕ Fin m → ℝ := fun k => if h : posSupp X b a k then g ⟨k, h⟩ else 0 with hGdef
    have hGoff : ∀ k, ¬ posSupp X b a k → G k = 0 := fun k hk => by simp [hGdef, hk]
    have hsum : (∑ k, G k • augCol X k) = 0 := by
      rw [← sub_to_univ (posSupp X b a) (augCol X) G hGoff]
      rw [← hg]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [hGdef, k.2]
    rw [augSum] at hsum
    set d : Fin n → ℝ := fun j => G (Sum.inl j) with hd
    have hXd : ∀ i, ∑ j, X i j * d j = G (Sum.inr i) := by
      intro i
      have := congrFun hsum i
      simp only [Pi.zero_apply] at this
      simp only [hd]; linarith
    -- small perturbations stay feasible
    have hev : ∀ᶠ t in nhds (0:ℝ), (∀ j, 0 ≤ a j + t * d j) ∧
        (∀ i, b i ≤ ∑ j, X i j * a j + t * G (Sum.inr i)) := by
      refine Filter.Eventually.and ?_ ?_
      · rw [Filter.eventually_all]
        intro j
        by_cases hj : 0 < a j
        · have ht : Filter.Tendsto (fun t : ℝ => a j + t * d j) (nhds 0) (nhds (a j + 0 * d j)) :=
            (tendsto_const_nhds.add (Filter.tendsto_id.mul tendsto_const_nhds))
          rw [zero_mul, add_zero] at ht
          exact (ht.eventually (lt_mem_nhds hj)).mono (fun t h => h.le)
        · have : d j = 0 := hGoff (Sum.inl j) hj
          exact Filter.Eventually.of_forall (fun t => by rw [this, mul_zero, add_zero]; exact hF.1 j)
      · rw [Filter.eventually_all]
        intro i
        by_cases hi : b i < ∑ j, X i j * a j
        · have ht : Filter.Tendsto (fun t : ℝ => ∑ j, X i j * a j + t * G (Sum.inr i)) (nhds 0)
              (nhds (∑ j, X i j * a j + 0 * G (Sum.inr i))) :=
            (tendsto_const_nhds.add (Filter.tendsto_id.mul tendsto_const_nhds))
          rw [zero_mul, add_zero] at ht
          exact (ht.eventually (lt_mem_nhds hi)).mono (fun t h => h.le)
        · have : G (Sum.inr i) = 0 := hGoff (Sum.inr i) hi
          exact Filter.Eventually.of_forall (fun t => by rw [this, mul_zero, add_zero]; exact hF.2 i)
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
    have feas : ∀ t, |t| < ε → a + t • d ∈ feasibleSet X b := by
      intro t ht
      have h := hεP (show dist t 0 < ε by simpa using ht)
      refine ⟨fun j => by simpa using h.1 j, fun i => ?_⟩
      have := h.2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have e : ∑ j, X i j * (t * d j) = t * G (Sum.inr i) := by
        rw [← hXd i, Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [e]; exact this
    set t := ε / 2
    have ht : |t| < ε := by rw [abs_of_pos (by positivity)]; simp only [t]; linarith
    have ht' : |-t| < ε := by rw [abs_neg]; exact ht
    have hseg : a ∈ openSegment ℝ (a + t • d) (a + (-t) • d) := by
      refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h1 := (hext _ (feas t ht) _ (feas (-t) ht') hseg).1
    have hd0 : d = 0 := by
      have : t • d = 0 := by
        have := congrArg (fun v => v - a) h1; simpa using this
      rcases smul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · exact h
    apply hk0
    have hG0 : G k0.1 = g k0 := by simp [hGdef, k0.2]
    rw [← hG0]
    rcases hk : k0.1 with j | i
    · have := congrFun hd0 j; simpa [hd] using this
    · rw [← hXd i, hd0]; simp
  · rintro ⟨hF, hli⟩
    refine ⟨hF, ?_⟩
    -- key claim: if a = α y + β z with y, z feasible, then y = a
    have key : ∀ y ∈ feasibleSet X b, ∀ z ∈ feasibleSet X b, ∀ α β : ℝ, 0 < α → 0 < β →
        α + β = 1 → α • y + β • z = a → y = a := by
      intro y hy z hz α β hα hβ hαβ hcomb
      have ha : ∀ j, a j = α * y j + β * z j := by
        intro j; rw [← hcomb]; simp
      have hsa : ∀ i, ∑ j, X i j * a j - b i =
          α * (∑ j, X i j * y j - b i) + β * (∑ j, X i j * z j - b i) := by
        intro i
        have : ∑ j, X i j * a j = α * ∑ j, X i j * y j + β * ∑ j, X i j * z j := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => by rw [ha j]; ring)
        rw [this]
        have hb : b i = α * b i + β * b i := by rw [← add_mul, hαβ, one_mul]
        linarith
      set d : Fin n → ℝ := y - a with hd
      set D : Fin n ⊕ Fin m → ℝ := fun k => match k with
        | Sum.inl j => d j
        | Sum.inr i => ∑ j, X i j * d j with hD
      have hDoff : ∀ k, ¬ posSupp X b a k → D k = 0 := by
        rintro (j | i) hk
        · simp only [posSupp, not_lt] at hk
          have h0 : a j = 0 := le_antisymm hk (hF.1 j)
          have hy0 := hy.1 j
          have hz0 := hz.1 j
          have : y j = 0 := by
            have := ha j
            nlinarith [mul_nonneg hα.le hy0, mul_nonneg hβ.le hz0]
          simp [hD, hd, this, h0]
        · simp only [posSupp, not_lt] at hk
          have h0 : ∑ j, X i j * a j - b i = 0 := by linarith [hF.2 i]
          have hy0 := hy.2 i
          have hz0 := hz.2 i
          have hys : ∑ j, X i j * y j - b i = 0 := by
            have := hsa i
            nlinarith [mul_nonneg hα.le (sub_nonneg.2 hy0), mul_nonneg hβ.le (sub_nonneg.2 hz0)]
          simp only [hD, hd, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          linarith
      have hsum : (∑ k, D k • augCol X k) = 0 := by
        rw [augSum]; funext i; simp [hD]
      rw [← sub_to_univ (posSupp X b a) (augCol X) D hDoff] at hsum
      have hz := Fintype.linearIndependent_iff.1 hli (fun k => D k.1) hsum
      funext j
      by_cases hj : posSupp X b a (Sum.inl j)
      · have := hz ⟨Sum.inl j, hj⟩
        simp only [hD, hd, Pi.sub_apply] at this
        linarith
      · have := hDoff _ hj
        simp only [hD, hd, Pi.sub_apply] at this
        linarith
    intro y hy z hz hseg
    obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hseg
    exact ⟨key y hy z hz α β hα hβ hαβ hcomb,
      key z hz y hy β α hβ hα (by linarith) (by rw [add_comm]; exact hcomb)⟩
