-- Prove2me | solution 1 for p05_k_uniform_marginals_support_bound_and_equality_bijections
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-06T16:27:07.915639+00:00
-- url     : https://prove2.me/submissions/2a62cc1c-848d-48e0-b891-8140ccfa5348

import Definitions.hex_f4.hex_8d.Def_P05UniformSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace P05UniformSupport

/-- A uniform image of a finite probability mass function requires at least
one supported atom per target value. -/
theorem support_card_ge_card_of_uniform_image
    {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (p : α → ℝ) (hp : IsPMF p) (f : α → β)
    (hu : UniformImage p f) :
    Fintype.card β ≤ (supportPoints p).card := by
  classical
  let s := supportPoints p
  have hsummass : ∑ x ∈ s, p x = 1 := by
    change (∑ x ∈ Finset.univ.filter (fun x => p x ≠ 0), p x) = 1
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun x => p x ≠ 0) (f := p)
    have hzero : ∑ x ∈ Finset.univ.filter (fun x => p x = 0), p x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    have hsplit' :
        (∑ x ∈ Finset.univ.filter (fun x => p x ≠ 0), p x) +
          (∑ x ∈ Finset.univ.filter (fun x => p x = 0), p x) = ∑ x, p x := by
      simpa only [show (fun x => ¬ p x ≠ 0) = (fun x => p x = 0) by
        funext x; simp] using hsplit
    rw [hzero, hp.2] at hsplit'
    simpa using hsplit'
  have hbound : (∑ x ∈ s, p x) ≤ (s.card : ℝ) / (Fintype.card β : ℝ) := by
    calc
      (∑ x ∈ s, p x) ≤ ∑ x ∈ s, (1 / (Fintype.card β : ℝ)) := by
        apply Finset.sum_le_sum
        intro x hx
        have hximg : p x ≤ push p f (f x) := by
          have hsingle := Finset.single_le_sum
            (s := (Finset.univ : Finset {z : α // f z = f x}))
            (f := fun z => p z.1)
            (fun z hz => hp.1 z.1)
            (Finset.mem_univ ⟨x, rfl⟩)
          simpa [push] using hsingle
        rw [hu (f x)] at hximg
        exact hximg
      _ = (s.card : ℝ) / (Fintype.card β : ℝ) := by
        simp [div_eq_mul_inv]
  have hcardpos : (0 : ℝ) < Fintype.card β := by
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty β›
  have hfinal : (1 : ℝ) ≤ (s.card : ℝ) / (Fintype.card β : ℝ) := by
    rw [← hsummass]
    exact hbound
  have hreal : (Fintype.card β : ℝ) ≤ (s.card : ℝ) := by
    simpa using (le_div_iff₀ hcardpos).mp hfinal
  exact_mod_cast hreal

/-- If the support has exactly as many points as the uniform image, its
restriction to the support is a bijection. -/
theorem uniform_image_support_bijective
    {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (p : α → ℝ) (f : α → β) (hu : UniformImage p f)
    (heq : (supportPoints p).card = Fintype.card β) :
    Function.Bijective (fun x : {x // p x ≠ 0} => f x.1) := by
  classical
  let S := {x // p x ≠ 0}
  let fS : S → β := fun x => f x.1
  have hsurj : Function.Surjective fS := by
    intro y
    by_contra hnot
    have hzero : push p f y = 0 := by
      unfold push
      apply Finset.sum_eq_zero
      intro z hz
      have hpz : p z.1 = 0 := by
        by_contra hpz
        exact hnot ⟨⟨z.1, hpz⟩, z.2⟩
      exact hpz
    have hcardpos : (0 : ℝ) < Fintype.card β := by
      exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty β›
    have hpos : (0 : ℝ) < 1 / (Fintype.card β : ℝ) :=
      div_pos zero_lt_one hcardpos
    rw [hu y] at hzero
    linarith
  have hcardS : Fintype.card S = Fintype.card β := by
    have hcard' : Fintype.card S = (supportPoints p).card := by
      simpa [S, supportPoints] using
        (Fintype.card_subtype (fun x => p x ≠ 0))
    exact hcard'.trans heq
  let e : β ≃ S := Fintype.equivOfCardEq hcardS.symm
  let g : β → β := fun y => fS (e y)
  have hgsurj : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨e.symm x, by simpa [g] using hx⟩
  have hginj : Function.Injective g := Finite.injective_iff_surjective.mpr hgsurj
  constructor
  · intro a b hab
    exact e.symm.injective (hginj (by simpa [g] using hab))
  · exact hsurj

/-- In the equality case every supported atom has the uniform mass. -/
theorem uniform_image_support_weights
    {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (p : α → ℝ) (f : α → β) (hu : UniformImage p f)
    (heq : (supportPoints p).card = Fintype.card β)
    (x : {x // p x ≠ 0}) :
    p x.1 = 1 / (Fintype.card β : ℝ) := by
  classical
  have hbij := uniform_image_support_bijective p f hu heq
  rw [← hu (f x.1)]
  unfold push
  symm
  apply Fintype.sum_eq_single (⟨x.1, rfl⟩ : {z // f z = f x.1})
  intro z hne
  by_contra hpz
  have hxs : (⟨z.1, hpz⟩ : {w // p w ≠ 0}) = x :=
    hbij.1 (z.2.trans rfl)
  have hval : z.1 = x.1 := congrArg Subtype.val hxs
  have hzeq : z = ⟨x.1, rfl⟩ := Subtype.ext hval
  exact hne hzeq

/-- The minimum-support bound for a distribution with uniform `k`-coordinate
marginals. -/
theorem support_lower_bound {N k : ℕ} (_hk : 2 ≤ k) (hN : k ≤ N)
    (p : BitString N → ℝ) (hp : IsPMF p) (hu : KUniform (N := N) (k := k) p) :
    2 ^ k ≤ (supportPoints p).card := by
  classical
  let e : Fin k → Fin N := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hN⟩
  have he : Function.Injective e := by
    intro i j hij
    have hv : (e i).val = (e j).val := congrArg (fun z : Fin N => z.val) hij
    exact Fin.ext (by simpa [e] using hv)
  have h := support_card_ge_card_of_uniform_image p hp (fun x i => x (e i))
    (hu e he)
  simpa [supportPoints, Fintype.card_fun] using h

/--
For a finite distribution on `N` Boolean coordinates with `k`-uniform
marginals (`N ≥ k ≥ 2`), the support has size at least `2^k`. If the support
has size exactly `2^k`, then every injectively selected `k`-coordinate
projection is a bijection from the support to `BitString k`, and every
nonzero atom has mass `2^(-k)`.
-/
theorem support_bound_and_equality {N k : ℕ} (hk : 2 ≤ k) (hN : k ≤ N)
    (p : BitString N → ℝ) (hp : IsPMF p) (hu : KUniform (N := N) (k := k) p) :
    (2 ^ k ≤ (supportPoints p).card) ∧
    ((supportPoints p).card = 2 ^ k →
      (∀ e : Fin k → Fin N, Function.Injective e →
        Function.Bijective (fun x : {x // p x ≠ 0} => fun i => x.1 (e i))) ∧
      (∀ x : {x // p x ≠ 0}, p x.1 = 1 / (2 ^ k : ℝ))) := by
  refine ⟨support_lower_bound hk hN p hp hu, ?_⟩
  intro heq
  have hcard : (supportPoints p).card = Fintype.card (BitString k) := by
    simpa [Fintype.card_fun] using heq
  constructor
  · intro e he
    exact uniform_image_support_bijective p (fun x i => x (e i)) (hu e he) hcard
  · intro x
    let e : Fin k → Fin N := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hN⟩
    have he : Function.Injective e := by
      intro i j hij
      have hv : (e i).val = (e j).val := congrArg (fun z : Fin N => z.val) hij
      exact Fin.ext (by simpa [e] using hv)
    simpa [Fintype.card_fun] using
      (uniform_image_support_weights p (fun x i => x (e i)) (hu e he) hcard x)

end P05UniformSupport

theorem solution {N k : ℕ} (hk : 2 ≤ k) (hN : k ≤ N)
    (p : P05UniformSupport.BitString N → ℝ) (hp : P05UniformSupport.IsPMF p)
    (hu : P05UniformSupport.KUniform (N := N) (k := k) p) :
    (2 ^ k ≤ (P05UniformSupport.supportPoints p).card) ∧
    ((P05UniformSupport.supportPoints p).card = 2 ^ k →
      (∀ e : Fin k → Fin N, Function.Injective e →
        Function.Bijective (fun x : {x // p x ≠ 0} => fun i => x.1 (e i))) ∧
      (∀ x : {x // p x ≠ 0}, p x.1 = 1 / (2 ^ k : ℝ))) :=
  P05UniformSupport.support_bound_and_equality hk hN p hp hu

#print axioms solution
