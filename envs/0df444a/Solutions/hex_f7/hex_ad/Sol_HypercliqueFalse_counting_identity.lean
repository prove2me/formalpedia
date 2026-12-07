-- Prove2me | solution 1 for HypercliqueFalse.counting_identity
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:09:49.936623+00:00
-- url     : https://prove2.me/submissions/5524e621-7210-4e17-bbaf-758f09277f08

import Mathlib
import Definitions.hex_07.hex_5d.Def_HypercliqueFalse_IsHyperclique
import Definitions.hex_b6.hex_45.Def_HypercliqueFalse_edgeIndicator
import Definitions.hex_4b.hex_f5.Def_HypercliqueFalse_hyperPoly

set_option autoImplicit false

namespace HCF
open HypercliqueFalse

variable {n h k : ℕ}

theorem image_restrict (x : Fin k → Fin n) (S : {S : Finset (Fin k) // S.card = h}) :
    (Finset.univ.image fun t => x (S.1.orderEmbOfFin S.2 t)) = S.1.image x := by
  classical
  rw [show (fun t => x (S.1.orderEmbOfFin S.2 t)) = x ∘ (S.1.orderEmbOfFin S.2) from rfl,
    ← Finset.image_image, Finset.image_orderEmbOfFin_univ]

theorem all_iff (hh : 2 ≤ h) (hk : h ≤ k) (G : Hypergraph n h) (x : Fin k → Fin n) :
    (∀ S : {S : Finset (Fin k) // S.card = h}, S.1.image x ∈ G.E) ↔
      (Function.Injective x ∧ IsHyperclique G k (Finset.univ.image x)) := by
  classical
  constructor
  · intro hall
    have hinj : Function.Injective x := by
      intro i j hij
      by_contra hne
      obtain ⟨S, hS1, -, hS3⟩ := Finset.exists_subsuperset_card_eq (n := h)
        (Finset.subset_univ ({i, j} : Finset (Fin k)))
        (by rw [Finset.card_pair hne]; exact hh) (by simpa using hk)
      have hE := G.card_eq _ (hall ⟨S, hS3⟩)
      have hinjon : Set.InjOn x S := by
        rw [← Finset.card_image_iff]; simpa [hS3] using hE
      exact hne (hinjon (hS1 (by simp)) (hS1 (by simp)) hij)
    refine ⟨hinj, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj]; simp
    · intro t ht htc
      set S := Finset.univ.filter (fun i => x i ∈ t) with hSdef
      have himg : S.image x = t := by
        ext y; constructor
        · intro hy; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          simpa [hSdef] using hi
        · intro hy
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (ht hy)
          exact Finset.mem_image.mpr ⟨i, by simpa [hSdef] using hy, rfl⟩
      have hSc : S.card = h := by
        rw [← htc, ← himg, Finset.card_image_of_injective _ hinj]
      have := hall ⟨S, hSc⟩
      simpa [himg] using this
  · rintro ⟨hinj, -, hcl⟩ S
    apply hcl
    · exact Finset.image_subset_image (Finset.subset_univ _)
    · rw [Finset.card_image_of_injective _ hinj]; exact S.2

open Classical in
theorem poly_eq (hh : 2 ≤ h) (hk : h ≤ k) (G : Hypergraph n h) :
    hyperPoly (k := k) (m := n) (fun _ y => edgeIndicator G y) =
      ((Finset.univ.filter fun x : Fin k → Fin n =>
        Function.Injective x ∧ IsHyperclique G k (Finset.univ.image x)).card : ℤ) := by
  classical
  unfold hyperPoly
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ S : {S : Finset (Fin k) // S.card = h},
      edgeIndicator G (fun t => x (S.1.orderEmbOfFin S.2 t)) =
        if S.1.image x ∈ G.E then 1 else 0 := by
    intro S; unfold edgeIndicator; rw [image_restrict]
  rw [Finset.prod_congr rfl (fun S _ => this S), Finset.prod_boole]
  simp only [Finset.mem_univ, true_imp_iff]
  by_cases hc : ∀ S : {S : Finset (Fin k) // S.card = h}, S.1.image x ∈ G.E
  · rw [if_pos hc, if_pos ((all_iff hh hk G x).mp hc)]; simp
  · rw [if_neg hc, if_neg (fun h' => hc ((all_iff hh hk G x).mpr h'))]; simp

open Classical in
theorem fiber_card (s : Finset (Fin n)) (hs : s.card = k) :
    (Finset.univ.filter fun x : Fin k → Fin n =>
        Function.Injective x ∧ Finset.univ.image x = s).card = k.factorial := by
  classical
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = k.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hperm]
  symm
  apply Finset.card_bij (fun σ _ => fun i => s.orderEmbOfFin hs (σ i))
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(s.orderEmbOfFin hs).injective.comp σ.injective, ?_⟩
    rw [show (fun i => s.orderEmbOfFin hs (σ i)) = (s.orderEmbOfFin hs) ∘ σ from rfl,
      ← Finset.image_image, Finset.image_univ_equiv, Finset.image_orderEmbOfFin_univ]
  · intro σ _ τ _ heq
    ext i
    have := congrFun heq i
    exact congrArg Fin.val ((s.orderEmbOfFin hs).injective this)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hinj, himg⟩ := hx
    have hmem : ∀ i, x i ∈ s := fun i => himg ▸ Finset.mem_image_of_mem x (Finset.mem_univ i)
    let f : Fin k → Fin k := fun i => (s.orderIsoOfFin hs).symm ⟨x i, hmem i⟩
    have hf : Function.Injective f := by
      intro i j hij
      have := congrArg Subtype.val ((s.orderIsoOfFin hs).symm.injective hij)
      exact hinj this
    refine ⟨Equiv.ofBijective f hf.bijective_of_finite, Finset.mem_univ _, ?_⟩
    funext i
    simp only [Equiv.ofBijective_apply, f]
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem main (hh : 2 ≤ h) (hk : h ≤ k) (G : Hypergraph n h) :
    hyperPoly (k := k) (m := n) (fun _ y => edgeIndicator G y) =
        (k.factorial : ℤ) * ({s : Finset (Fin n) | IsHyperclique G k s}.ncard : ℤ) := by
  classical
  rw [poly_eq hh hk G]
  set T := Finset.univ.filter (fun s : Finset (Fin n) => IsHyperclique G k s) with hT
  have hset : {s : Finset (Fin n) | IsHyperclique G k s} = ↑T := by ext; simp [hT]
  rw [hset, Set.ncard_coe_finset]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin k → Fin n => Finset.univ.image x) (t := T)
    (by intro x hx; have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx); exact Finset.mem_coe.mpr (by rw [hT, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hx'.2.2⟩))]
  have : ∀ s ∈ T, ((Finset.univ.filter fun x : Fin k → Fin n =>
        Function.Injective x ∧ IsHyperclique G k (Finset.univ.image x)).filter
          (fun x => Finset.univ.image x = s)).card = k.factorial := by
    intro s hs
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [← fiber_card s hs.1, Finset.filter_filter]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hs⟩, h3⟩
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  push_cast; ring

end HCF

open HypercliqueFalse in
theorem solution (n h k : ℕ) (hh : 2 ≤ h) (hk : h ≤ k) (G : Hypergraph n h) :
    hyperPoly (k := k) (m := n) (fun _ y => edgeIndicator G y) =
        (k.factorial : ℤ) * ({s : Finset (Fin n) | IsHyperclique G k s}.ncard : ℤ) ∧
      ((∃ s, IsHyperclique G k s) ↔
        0 < hyperPoly (k := k) (m := n) (fun _ y => edgeIndicator G y)) := by
  refine ⟨HCF.main hh hk G, ?_⟩
  rw [HCF.main hh hk G]
  have hf : (0 : ℤ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  constructor
  · rintro ⟨s, hs⟩
    apply mul_pos hf
    have : ({s : Finset (Fin n) | IsHyperclique G k s}).ncard ≠ 0 := by
      exact Set.ncard_ne_zero_of_mem (s := {s : Finset (Fin n) | IsHyperclique G k s}) (a := s) hs
        (Set.toFinite _)
    exact_mod_cast Nat.pos_of_ne_zero this
  · intro hpos
    have : ({s : Finset (Fin n) | IsHyperclique G k s}).ncard ≠ 0 := by
      intro h0; rw [h0] at hpos; simp at hpos
    obtain ⟨s, hs⟩ := Set.nonempty_of_ncard_ne_zero this
    exact ⟨s, hs⟩
