-- Prove2me | solution 1 for GMRDiversity.lemma_2_step_ii
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:03:47.547257+00:00
-- url     : https://prove2.me/submissions/5f7f65b0-f398-4b12-bdba-b069b5682ba9

import Mathlib
import Definitions.hex_8e.hex_be.Def_ExtremalForrelation_Nonadaptive_Basic
import Definitions.hex_75.hex_8b.Def_GMRDiversity_Nondeg

section
namespace GMRDiversity.Dev.Alg
open ExtremalForrelation.Nonadaptive

theorem dot_add_left {n : ℕ} (x y z : V n) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_right {n : ℕ} (x y z : V n) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_smul_left {n : ℕ} (c : ZMod 2) (x y : V n) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

/-- `dot · y` as a linear functional. -/
def dotL {n : ℕ} (y : V n) : V n →ₗ[ZMod 2] ZMod 2 where
  toFun v := dot v y
  map_add' a b := dot_add_left a b y
  map_smul' c a := by simpa using dot_smul_left c a y

theorem natCard_eq_pow {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Finite M] :
    Nat.card M = 2 ^ Module.finrank (ZMod 2) M := by
  haveI := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2)]
  simp [ZMod.card]

theorem zmod2_add_self (t : ZMod 2) : t + t = 0 := by revert t; decide

theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b; decide

end GMRDiversity.Dev.Alg
end

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive GMRDiversity.Dev.Alg

theorem chk_lemma_2_step_ii {n s : ℕ} (S : Submodule (ZMod 2) (V n)) (hS : Nondeg S)
    (u : Fin s → V n) (hu : LinearIndependent (ZMod 2) u)
    (hspan : Submodule.span (ZMod 2) (Set.range u) = S) (x : V n) :
    Function.Bijective (fun q : S => fun i => dot (u i) (q : V n)) ∧
    (∃! q : V n, q ∈ S ∧ ∀ i, dot (u i) q = dot (u i) x) ∧
    (∀ q : V n, q ∈ S → (∀ i, dot (u i) q = dot (u i) x) → x + q ∈ orth S) := by
  -- orthogonality to the basis gives membership in the orthogonal complement
  have horth : ∀ q : V n, (∀ i, dot (u i) q = 0) → q ∈ orth S := by
    intro q hq t ht
    rw [← hspan] at ht
    have : Submodule.span (ZMod 2) (Set.range u) ≤ LinearMap.ker (dotL q) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hq i
    exact this ht
  have hinj : Function.Injective (fun q : S => fun i => dot (u i) (q : V n)) := by
    intro a b hab
    have h0 : ∀ i, dot (u i) ((a : V n) + (b : V n)) = 0 := by
      intro i
      have := congrFun hab i
      simp only at this
      rw [dot_add_right, this]
      exact zmod2_add_self _
    have hmem : (a : V n) + b ∈ orth S := horth _ h0
    have hmem2 : (a : V n) + b ∈ S := S.add_mem a.2 b.2
    have : (a : V n) + b ∈ S ⊓ orth S := ⟨hmem2, hmem⟩
    rw [hS] at this
    have h3 : (a : V n) + b = 0 := this
    apply Subtype.ext
    funext k
    have := congrFun h3 k
    simp only [Pi.add_apply, Pi.zero_apply] at this
    exact zmod2_eq_of_add_eq_zero this
  have hfr : Module.finrank (ZMod 2) S = s := by
    rw [← hspan, finrank_span_eq_card hu]; simp
  have hbij : Function.Bijective (fun q : S => fun i => dot (u i) (q : V n)) := by
    apply hinj.bijective_of_nat_card_le
    rw [natCard_eq_pow (M := S), hfr]
    simp [Nat.card_eq_fintype_card, Fintype.card_fun]
  have hex : ∃ q : S, ∀ i, dot (u i) (q : V n) = dot (u i) x :=
    (by obtain ⟨q, hq⟩ := hbij.2 (fun i => dot (u i) x); exact ⟨q, fun i => congrFun hq i⟩)
  refine ⟨hbij, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hex
    refine ⟨q, ⟨q.2, hq⟩, ?_⟩
    rintro y ⟨hyS, hy⟩
    have := @hinj ⟨y, hyS⟩ q (funext fun i => by simp only; rw [hy i, hq i])
    exact congrArg Subtype.val this
  · intro q _ hq
    apply horth
    intro i
    rw [dot_add_right, hq i]
    exact zmod2_add_self _

end GMRDiversity
end

theorem solution : type_of% @GMRDiversity.chk_lemma_2_step_ii := @GMRDiversity.chk_lemma_2_step_ii
