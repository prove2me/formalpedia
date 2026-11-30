-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Tf.trace_nil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:45:33.093023+00:00
-- url     : https://prove2.me/submissions/c172713e-5c21-4e14-99ad-dac8ee5bece3

import Mathlib
import Definitions.hex_e6.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Module
namespace UpperTheory.V.Z.Sym.Tf
variable {Λ M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
private theorem iter_lemma (n : Λ → End ℂ M) (Θ : End ℂ M) (σ : Λ → Λ) (h : ∀ a, Θ * n a = n (σ a) * Θ) :
    ∀ (k : ℕ) (b : Λ), Θ ^ k * n b = n (σ^[k] b) * Θ ^ k := by
  intro k
  induction k with
  | zero => intro b; simp
  | succ k ih =>
    intro b
    rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, Function.iterate_succ_apply]
private theorem mul_pow_eq_prod_range_iterate_mul_pow_of_semiconj (n : Λ → End ℂ M) (Θ : End ℂ M) (σ : Λ → Λ) (h : ∀ a, Θ * n a = n (σ a) * Θ)
    (a : Λ) : ∀ k : ℕ, (n a * Θ) ^ k = ((List.range k).map (fun i => n (σ^[i] a))).prod * Θ ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, mul_assoc, ← mul_assoc (Θ ^ k), iter_lemma n Θ σ h]
    simp [List.range_succ, pow_succ, mul_assoc]
private theorem list_prod_mem_ideal_pow_length {R : Type} [CommRing R] (I : Ideal R) :
    ∀ l : List R, (∀ x ∈ l, x ∈ I) → l.prod ∈ I ^ l.length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro hl
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Ideal.mul_mem_mul (hl x (by simp)) (ih fun y hy => hl y (by simp [hy]))
private theorem exists_prod_range_iterate_eq_zero_of_commute_of_isNilpotent (n : Λ → End ℂ M) (σ : Λ → Λ) (hc : ∀ a b, Commute (n a) (n b))
    (hn : ∀ a, IsNilpotent (n a)) (a : Λ) :
    ∃ m : ℕ, ((List.range m).map (fun i => n (σ^[i] a))).prod = 0 := by
  let A := Algebra.adjoin ℂ (Set.range n)
  letI : CommRing A := Algebra.adjoinCommRingOfComm ℂ (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hc x y)
  haveI : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_nilradical (R := A)
  let g : ℕ → A := fun i => ⟨n (σ^[i] a), Algebra.subset_adjoin ⟨σ^[i] a, rfl⟩⟩
  have hmem : ∀ i, g i ∈ nilradical A := by
    intro i
    obtain ⟨k, hk⟩ := hn (σ^[i] a)
    exact ⟨k, Subtype.ext (by simpa [g] using hk)⟩
  have hP := list_prod_mem_ideal_pow_length (nilradical A) ((List.range m).map g) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hmem i)
  simp only [List.length_map, List.length_range, hm, Ideal.zero_eq_bot, Ideal.mem_bot] at hP
  refine ⟨m, ?_⟩
  have h2 := congrArg A.val hP
  rw [map_list_prod, map_zero, List.map_map] at h2
  exact h2
end UpperTheory.V.Z.Sym.Tf
end

set_option autoImplicit false
open Module
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Tf
variable {Λ M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
namespace UpperTheory.V.Z.Sym.Tf
theorem _root_.solution (n : Λ → End ℂ M) (Θ : End ℂ M) (σ : Λ → Λ) (hc : ∀ a b, Commute (n a) (n b)) (hn : ∀ a, IsNilpotent (n a))
    (h : ∀ a, Θ * n a = n (σ a) * Θ) (a : Λ) : LinearMap.trace ℂ M (n a * Θ) = 0 := by
  obtain ⟨m, hm⟩ := exists_prod_range_iterate_eq_zero_of_commute_of_isNilpotent n σ hc hn a
  have hnil : IsNilpotent (n a * Θ) := ⟨m, by rw [mul_pow_eq_prod_range_iterate_mul_pow_of_semiconj n Θ σ h a m, hm, zero_mul]⟩
  exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
end UpperTheory.V.Z.Sym.Tf
