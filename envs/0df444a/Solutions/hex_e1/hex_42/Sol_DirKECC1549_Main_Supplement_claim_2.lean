-- Prove2me | solution 1 for DirKECC1549.Main.Supplement.claim_2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:48:12.425017+00:00
-- url     : https://prove2.me/submissions/be6bbebe-2cb0-49f4-b289-69ae8744f3b3

import Mathlib
import Definitions.hex_96.hex_7b.Def_DirKECC1549_Main_Supplement_Undirected

set_option autoImplicit false
open Finset DirKECC1549.Main.Supplement
private lemma adjacent_conn {n k : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n} (adj : G.Adj x y) : UKVertexConnected k G x y := by
  intro X nx ny _; refine ⟨adj.toWalk,?_⟩; simpa [SimpleGraph.Adj.toWalk] using And.intro nx ny
private lemma no_walk {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {x y : Fin n} (ne : x ≠ y) (isolated : ∀ z, G.Adj x z → z ∈ X) : ¬ UReachAvoid G X x y := by
  rintro ⟨p,hp⟩; cases p with
  | nil => exact ne rfl
  | cons a p => exact hp _ (List.mem_cons_of_mem _ p.start_mem_support) (isolated _ a)

theorem solution (k : ℕ) (hk : 7 ≤ k) (x y : Fin (k + 2))
    (hx : (x : ℕ) < 3 * ell k) (hy : (y : ℕ) < 3 * ell k) (hxy : x ≠ y) :
    UKVertexConnected k (Jk k) x y ↔ (x : ℕ) / 3 ≠ (y : ℕ) / 3 := by
  classical
  constructor
  · intro conn same
    let first := 3 * (x.val / 3)
    have bound : first + 2 < k+2 := by dsimp [first]; unfold ell at hx; omega
    let f (i : Fin 3) : Fin (k+2) := ⟨first+i,by omega⟩
    have inj : Function.Injective f := by intro i j e; apply Fin.ext; have := congrArg Fin.val e; dsimp [f] at this; omega
    let triple := Finset.univ.image f
    have card : triple.card = 3 := by simp [triple,Finset.card_image_of_injective _ inj]
    have belongs (v : Fin (k+2)) (e : v.val / 3 = x.val / 3) : v ∈ triple := by
      apply Finset.mem_image.mpr; refine ⟨⟨v.val % 3,by omega⟩,Finset.mem_univ _,?_⟩; apply Fin.ext; dsimp [f,first]; omega
    have reachable := conn tripleᶜ (by simpa using belongs x rfl) (by simpa using belongs y same.symm) (by rw [Finset.card_compl,card,Fintype.card_fin]; omega)
    apply no_walk hxy _ reachable
    intro z adj; apply Finset.mem_compl.mpr; intro hz; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    have hi := i.isLt; have low : (f i).val < 3 * ell k := by dsimp [f,first]; omega
    have equal : (f i).val / 3 = x.val / 3 := by dsimp [f,first]; omega
    simp [Jk,SimpleGraph.fromRel_adj,hx,low,equal,not_le.mpr hx,not_le.mpr low] at adj
  · intro diff; apply adjacent_conn; rw [Jk,SimpleGraph.fromRel_adj]; exact ⟨hxy,Or.inl (Or.inl ⟨hx,hy,diff⟩)⟩
