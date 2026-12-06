-- Prove2me | solution 1 for UnitaryQIPPSPACE.lemma_4_11
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T07:24:17.683618+00:00
-- url     : https://prove2.me/submissions/a5e86926-ff25-4675-92e5-0b17bb9a146f

import Mathlib
import Definitions.hex_ff.hex_1e.Def_UnitaryQIPPSPACE_boolPhaseGate

set_option autoImplicit false

namespace UQ411
open Finset UnitaryQIPPSPACE

lemma xor_dec (u v : ZMod 2) :
    Bool.xor (decide (u = 1)) (decide (v = 1)) = decide (u + v = 1) := by
  revert u v; decide

lemma bxor_dec (b : Bool) (v : ZMod 2) :
    decide ((if b = true then (1 : ZMod 2) else 0) + v = 1) = Bool.xor b (decide (v = 1)) := by
  revert b v; decide

lemma two_z (u : ZMod 2) : u + u = 0 := by revert u; decide

lemma odd_dec {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    decide (Odd (s.filter p).card) = decide ((∑ i ∈ s, if p i then (1 : ZMod 2) else 0) = 1) := by
  have h : ((s.filter p).card : ZMod 2) = ∑ i ∈ s, if p i then (1 : ZMod 2) else 0 := by
    rw [card_filter]; push_cast; rfl
  rw [decide_eq_decide, ← ZMod.natCast_eq_one_iff_odd, h]

lemma xs_eq {m j : ℕ} (a : Fin j → Bits m) (S : Finset (Fin j)) (k : Fin m) :
    xorSet a S k = decide ((∑ i ∈ S, if a i k = true then (1 : ZMod 2) else 0) = 1) := by
  unfold xorSet; exact odd_dec _ _

lemma xs_image {m j : ℕ} (a : Fin (j+1) → Bits m) (S : Finset (Fin j)) :
    xorSet a (S.image Fin.castSucc) = xorSet (fun i => a (Fin.castSucc i)) S := by
  funext k
  rw [xs_eq, xs_eq, sum_image (fun x _ y _ h => Fin.castSucc_injective _ h)]

lemma xs_insert {m j : ℕ} (a : Fin (j+1) → Bits m) (S : Finset (Fin j)) :
    xorSet a (insert (Fin.last j) (S.image Fin.castSucc)) =
      Bits.xor (a (Fin.last j)) (xorSet (fun i => a (Fin.castSucc i)) S) := by
  funext k
  have hn : Fin.last j ∉ S.image Fin.castSucc := by
    simp [Fin.castSucc_ne_last]
  rw [xs_eq, sum_insert hn, bxor_dec, ← xs_eq, xs_image]
  rfl

lemma bx_assoc {m : ℕ} (x y z : Bits m) : Bits.xor x (Bits.xor y z) = Bits.xor (Bits.xor x y) z := by
  funext i; simp [Bits.xor, Bool.xor_assoc]

lemma sum_split {M : Type} [AddCommMonoid M] {j : ℕ} (f : Finset (Fin (j+1)) → M) :
    ∑ U, f U = ∑ S : Finset (Fin j), f (S.image Fin.castSucc) +
      ∑ S : Finset (Fin j), f (insert (Fin.last j) (S.image Fin.castSucc)) := by
  have hu : (univ : Finset (Fin (j+1))) = insert (Fin.last j) (univ.image Fin.castSucc) := by
    ext i; induction i using Fin.lastCases <;> simp
  have hinj : ∀ s t : Finset (Fin j), s.image Fin.castSucc = t.image Fin.castSucc → s = t :=
    fun s t h => Finset.image_injective (Fin.castSucc_injective _) h
  rw [← powerset_univ, hu, sum_powerset_insert (by simp [Fin.castSucc_ne_last]), powerset_image,
    sum_image (fun s _ t _ h => hinj s t h), sum_image (fun s _ t _ h => hinj s t h),
    powerset_univ]

lemma part1 {m : ℕ} (g : Bits m → Bool) : ∀ (j : ℕ) (a : Fin j → Bits m) (x : Bits m),
    iterDiff g (List.ofFn a) x =
      decide ((∑ S : Finset (Fin j), if g (Bits.xor x (xorSet a S)) = true then (1 : ZMod 2) else 0) = 1)
  | 0, a, x => by
    have h0 : xorSet a ∅ = Bits.zero m := by funext k; simp [xorSet, Bits.zero]
    have hx : Bits.xor x (Bits.zero m) = x := by funext i; simp [Bits.xor, Bits.zero]
    have hU : (univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp [eq_iff_true_of_subsingleton]
    rw [hU, sum_singleton, h0, hx]
    simp only [List.ofFn_zero, iterDiff, List.foldl_nil]
    cases g x <;> decide
  | j+1, a, x => by
    have hstep : iterDiff g (List.ofFn a) =
        bdelta (a (Fin.last j)) (iterDiff g (List.ofFn fun i => a (Fin.castSucc i))) := by
      unfold iterDiff
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
      rfl
    rw [hstep]
    unfold bdelta
    rw [part1 g j _ x, part1 g j _ (Bits.xor x (a (Fin.last j))), xor_dec, sum_split]
    simp only [xs_image, xs_insert, bx_assoc]

lemma xs_symmDiff {m j : ℕ} (a : Fin j → Bits m) (A B : Finset (Fin j)) :
    xorSet a (symmDiff A B) = Bits.xor (xorSet a A) (xorSet a B) := by
  funext k
  simp only [Bits.xor]
  rw [xs_eq, xs_eq, xs_eq, xor_dec]
  congr 1
  have e : ∀ S : Finset (Fin j), (∑ i ∈ S, if a i k = true then (1 : ZMod 2) else 0) =
      ∑ i, if i ∈ S then (if a i k = true then (1 : ZMod 2) else 0) else 0 := by
    intro S; rw [sum_ite_mem, univ_inter]
  rw [e, e, e, ← sum_add_distrib]
  refine congrArg (· = 1) (sum_congr rfl fun i _ => ?_)
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
    simp [mem_symmDiff, hA, hB, two_z]

theorem main {m j : ℕ} (g : Bits m → Bool) (a : Fin j → Bits m) :
    (∀ x : Bits m, iterDiff g (List.ofFn a) x =
      decide (Odd (Finset.univ.filter fun S : Finset (Fin j) =>
        g (Bits.xor x (xorSet a S)) = true).card)) ∧
    (j = m → ∃ c : Bool, ∀ x : Bits m, iterDiff g (List.ofFn a) x = c) := by
  refine ⟨fun x => by rw [part1 g j a x, odd_dec], ?_⟩
  rintro rfl
  simp only [part1 g j a]
  by_cases hinj : Function.Injective (xorSet a)
  · refine ⟨decide ((∑ y : Bits j, if g y = true then (1 : ZMod 2) else 0) = 1), fun x => ?_⟩
    have hbij : Function.Bijective (xorSet a) :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
    have hinv : Function.Involutive (Bits.xor x) := fun y => by
      funext i; simp [Bits.xor]
    rw [hbij.sum_comp (fun y => if g (Bits.xor x y) = true then (1 : ZMod 2) else 0),
      hinv.bijective.sum_comp (fun y => if g y = true then (1 : ZMod 2) else 0)]
  · refine ⟨false, fun x => ?_⟩
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨S, S', hSS, hne⟩ := hinj
    set T := symmDiff S S'
    have hT0 : ∀ U, xorSet a (symmDiff U T) = xorSet a U := by
      intro U
      rw [xs_symmDiff, xs_symmDiff, hSS]
      funext i; simp [Bits.xor]
    have hTne : T.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      exact hne (symmDiff_eq_bot.1 h)
    obtain ⟨t, ht⟩ := hTne
    set F : Finset (Fin j) → ZMod 2 := fun U => if g (Bits.xor x (xorSet a U)) = true then 1 else 0
    have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin j))) (fun U => t ∈ U) F
    have heq : ∑ U ∈ univ.filter (fun U => t ∈ U), F U =
        ∑ U ∈ univ.filter (fun U => t ∉ U), F U := by
      refine sum_nbij' (fun U => symmDiff U T) (fun U => symmDiff U T) ?_ ?_ ?_ ?_ ?_
      · intro U hU; simp only [mem_filter, mem_univ, true_and] at hU ⊢
        simp [mem_symmDiff, hU, ht]
      · intro U hU; simp only [mem_filter, mem_univ, true_and] at hU ⊢
        simp [mem_symmDiff, hU, ht]
      · intro U _; exact symmDiff_symmDiff_cancel_right T U
      · intro U _; exact symmDiff_symmDiff_cancel_right T U
      · intro U _; simp only [F, hT0]
    have : (∑ U, F U) = 0 := by rw [← hsplit, heq, two_z]
    show decide ((∑ U, F U) = 1) = false
    rw [this]; decide

end UQ411

open UQ411 in
theorem solution (m j : ℕ) (hm : 1 ≤ m) (g : UnitaryQIPPSPACE.Bits m → Bool)
    (a : Fin j → UnitaryQIPPSPACE.Bits m) :
    (∀ x : UnitaryQIPPSPACE.Bits m, UnitaryQIPPSPACE.iterDiff g (List.ofFn a) x =
      decide (Odd (Finset.univ.filter fun S : Finset (Fin j) =>
        g (UnitaryQIPPSPACE.Bits.xor x (UnitaryQIPPSPACE.xorSet a S)) = true).card)) ∧
    (j = m → ∃ c : Bool, ∀ x : UnitaryQIPPSPACE.Bits m,
      UnitaryQIPPSPACE.iterDiff g (List.ofFn a) x = c) :=
  main g a

#print axioms solution
