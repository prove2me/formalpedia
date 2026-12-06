-- Prove2me | solution 1 for DirKECC1549.Main.Supplement.claim_3
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:59:25.83193+00:00
-- url     : https://prove2.me/submissions/f70d03ff-7908-4e4c-a6af-7280319efa71

import Mathlib
import Definitions.hex_96.hex_7b.Def_DirKECC1549_Main_Supplement_Undirected
import Theorems.hex_e1.hex_42.Thm_DirKECC1549_Main_Supplement_claim_2

set_option autoImplicit false

open Finset
open Finset DirKECC1549.Main.Supplement
private lemma adjacentUK {n k : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n} (adj : G.Adj x y) : UKVertexConnected k G x y := by
  intro X nx ny _; exact ⟨adj.toWalk,by simpa [SimpleGraph.Adj.toWalk] using And.intro nx ny⟩
private lemma boundary_separate {k : ℕ} (hk : 7 ≤ k) (x y : Fin (k+2)) (hx : 3*ell k ≤ x.val) (hy : 3*ell k ≤ y.val) (ne : x ≠ y) : ¬ UKVertexConnected k (Jk k) x y := by
  intro conn
  let g : Fin (3*ell k) ↪ Fin (k+2) := Fin.castLEEmb (by unfold ell; omega)
  let X := univ.map g
  have mem (v : Fin (k+2)) : v ∈ X ↔ v.val < 3*ell k := by
    constructor
    · intro h; obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp h; exact a.isLt
    · intro h; exact Finset.mem_map.mpr ⟨⟨v.val,h⟩,mem_univ _,rfl⟩
  obtain ⟨p,hp⟩ := conn X (by simpa [mem] using not_lt.mpr hx) (by simpa [mem] using not_lt.mpr hy) (by simp [X]; unfold ell; omega)
  cases p with
  | nil => exact ne rfl
  | cons a p => apply hp _ (List.mem_cons_of_mem _ p.start_mem_support); apply (mem _).mpr; simp only [Jk,SimpleGraph.fromRel_adj] at a; omega

theorem solution (k : ℕ) (hk : 7 ≤ k) :
    hB k * 3 ^ ell k ≤ ((kvccFamily k (Jk k)).filter (fun K => K.card = ell k + 1)).card := by
  classical
  let rep (f : Fin (ell k) → Fin 3) (i : Fin (ell k)) : Fin (k+2) := ⟨3*i.val+(f i).val,by have := i.isLt; have := (f i).isLt; unfold ell at *; omega⟩
  let bd (b : Fin (hB k)) : Fin (k+2) := ⟨3*ell k+b.val,by have := b.isLt; unfold hB at this; unfold ell at *; omega⟩
  have low (f) (i) : (rep f i).val < 3*ell k := by dsimp [rep]; have := i.isLt; have := (f i).isLt; omega
  have group (f) (i) : (rep f i).val / 3 = i.val := by dsimp [rep]; have := (f i).isLt; omega
  have high (b) : 3*ell k ≤ (bd b).val := by simp [bd]
  let K (p : Fin (hB k) × (Fin (ell k) → Fin 3)) := insert (bd p.1) (univ.image (rep p.2))
  have repr (p) (v) : v ∈ K p ↔ v = bd p.1 ∨ ∃ i, rep p.2 i = v := by simp [K]
  have repInj (f) : Function.Injective (rep f) := by intro i j eq; apply Fin.ext; rw [← group f i,← group f j,eq]
  have different (f) (i) (b) : rep f i ≠ bd b := fun e => (not_lt.mpr (high b)) (e ▸ low f i)
  have ok (p) : K p ∈ (kvccFamily k (Jk k)).filter (fun S => S.card = ell k+1) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,⟩,?_⟩
    · refine ⟨⟨bd p.1,(repr p _).mpr (.inl rfl)⟩,?_,?_⟩
      · intro x hx y hy; by_cases eq : x=y
        · subst y; intro X hx _ _; exact ⟨.nil,by simpa using hx⟩
        apply adjacentUK; rw [Jk,SimpleGraph.fromRel_adj]; refine ⟨eq,?_⟩
        rcases (repr p x).mp hx with rfl | ⟨i,rfl⟩ <;> rcases (repr p y).mp hy with rfl | ⟨j,rfl⟩
        · contradiction
        · exact .inr (.inr ⟨low _ _,high _⟩)
        · exact .inl (.inr ⟨low _ _,high _⟩)
        · exact .inl (.inl ⟨low _ _,low _ _,by rw [group,group]; intro e; exact eq (congrArg _ (Fin.ext e))⟩)
      · intro B sub pair; apply Subset.antisymm _ sub; intro x hx
        by_contra missing
        by_cases h : x.val < 3*ell k
        · let i : Fin (ell k) := ⟨x.val/3,by omega⟩
          have hi := (repr p _).mpr (Or.inr ⟨i,rfl⟩)
          have ne : x ≠ rep p.2 i := fun eq => missing (eq ▸ hi)
          exact ((claim_2 k hk x _ h (low _ _) ne).mp (pair x hx _ (sub hi))) (group p.2 i).symm
        · have hb := (repr p _).mpr (Or.inl rfl); exact boundary_separate hk x _ (le_of_not_gt h) (high _) (fun eq => missing (eq ▸ hb)) (pair x hx _ (sub hb))
    · have nb : bd p.1 ∉ univ.image (rep p.2) := by simpa using fun i => different p.2 i p.1
      simp [K,nb,card_image_of_injective _ (repInj p.2)]
  have inj : Function.Injective K := by
    intro p q same
    have subs (v) (h : v ∈ K p) := (repr q v).mp (same ▸ h)
    apply Prod.ext
    · rcases subs _ ((repr p _).mpr (.inl rfl)) with e | ⟨i,e⟩
      · apply Fin.ext; have := congrArg Fin.val e; dsimp [bd] at this; omega
      · exact False.elim (different _ _ _ e)
    · funext i; rcases subs _ ((repr p _).mpr (.inr ⟨i,rfl⟩)) with e | ⟨j,e⟩
      · exact False.elim (different _ _ _ e)
      · have ij : j=i := by apply Fin.ext; rw [← group q.2 j,← group p.2 i,e]
        subst j; apply Fin.ext; have := congrArg Fin.val e; dsimp [rep] at this; omega
  have subset : univ.image K ⊆ _ := fun v hv => by obtain ⟨p,_,rfl⟩ := mem_image.mp hv; exact ok p
  have le := card_le_card subset; simpa [card_image_of_injective _ inj] using le
