-- Prove2me | solution 1 for PlanarDFVS.SingleExp.consistent_corners_even
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:32:58.984173+00:00
-- url     : https://prove2.me/submissions/5bb8eb94-46fd-4a5a-92bf-ffee01b3f797

import Mathlib
import Definitions.hex_fd.hex_78.Def_PlanarDFVS_SingleExp_Interfaces

open scoped BigOperators
open Classical

namespace PlanarDFVS.SingleExp

namespace ParityProof

variable {n m : ℕ} {G : Graph n m}

theorem fn_inj (E : Drawing G) : Function.Injective (faceNext E) := by
  intro x y h
  simp only [faceNext, reverseDart, Prod.mk.injEq, Bool.not_inj_iff] at h
  exact E.rot.injective (Prod.ext h.1 h.2)

theorem period (E : Drawing G) (d : Dart m) :
    ∃ p, 1 ≤ p ∧ p ≤ 2 * m ∧ (faceNext E)^[p] d = d := by
  have hcard : (Finset.univ : Finset (Dart m)).card < (Finset.range (2 * m + 1)).card := by
    simp [Fintype.card_prod]
    omega
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun i => (faceNext E)^[i] d) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.mem_range] at hi hj
  have key : ∀ a b, a < b → b ≤ 2 * m → (faceNext E)^[a] d = (faceNext E)^[b] d →
      ∃ p, 1 ≤ p ∧ p ≤ 2 * m ∧ (faceNext E)^[p] d = d := by
    intro a b hab hb h
    refine ⟨b - a, by omega, by omega, ?_⟩
    have e : b = a + (b - a) := by omega
    rw [e, Function.iterate_add_apply] at h
    exact ((fn_inj E).iterate a h).symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h (by omega) heq
  · exact key j i h (by omega) heq.symm

theorem maps_to (E : Drawing G) (d : Dart m) :
    ∀ x ∈ faceOrbit E d, faceNext E x ∈ faceOrbit E d := by
  intro x hx
  simp only [faceOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨i, hi, rfl⟩ := hx
  rcases Nat.lt_or_ge i (2 * m) with h | h
  · exact ⟨i + 1, by omega, Function.iterate_succ_apply' _ _ _⟩
  · obtain ⟨p, hp1, hp2, hp⟩ := period E d
    refine ⟨2 * m + 1 - p, by omega, ?_⟩
    rw [← Function.iterate_succ_apply' (faceNext E) i d]
    have e : i.succ = (2 * m + 1 - p) + p := by omega
    rw [e, Function.iterate_add_apply, hp]

theorem image_eq (E : Drawing G) (d : Dart m) :
    (faceOrbit E d).image (faceNext E) = faceOrbit E d := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact maps_to E d x hx
  · rw [Finset.card_image_of_injective _ (fn_inj E)]

theorem consistent_corners_even (n m : ℕ) (G : Graph n m) (E : Drawing G)
    (_hc : WeaklyConnected G) (_hm : 0 < m) (_hl : Loopless G)
    (f : Finset (Dart m)) (hf : f ∈ faces E) :
    Even (consistentCount E f) := by
  simp only [faces, Finset.mem_image, Finset.mem_univ, true_and] at hf
  obtain ⟨d, rfl⟩ := hf
  rw [← ZMod.natCast_eq_zero_iff_even]
  let β : Dart m → ZMod 2 := fun x => if x.2 then 1 else 0
  have hpt : ∀ x : Dart m, (if ¬ alternating E x then (1 : ZMod 2) else 0) =
      β x + β (faceNext E x) := by
    intro x
    simp only [alternating, faceNext, reverseDart, β, ne_eq, not_not]
    cases x.2 <;> cases (E.rot x).2 <;> simp <;> rfl
  have hsum : ∑ x ∈ faceOrbit E d, β (faceNext E x) = ∑ x ∈ faceOrbit E d, β x := by
    rw [← Finset.sum_image (f := β) (fun a _ b _ h => fn_inj E h), image_eq]
  unfold consistentCount
  rw [Finset.natCast_card_filter, Finset.sum_congr rfl (fun x _ => hpt x),
    Finset.sum_add_distrib, hsum]
  exact CharTwo.add_self_eq_zero _

end ParityProof

end PlanarDFVS.SingleExp

open PlanarDFVS.SingleExp in
theorem solution (n m : ℕ) (G : Graph n m) (E : Drawing G)
    (hc : WeaklyConnected G) (hm : 0 < m) (hl : Loopless G)
    (f : Finset (Dart m)) (hf : f ∈ faces E) :
    Even (consistentCount E f) :=
  ParityProof.consistent_corners_even n m G E hc hm hl f hf

#print axioms solution
