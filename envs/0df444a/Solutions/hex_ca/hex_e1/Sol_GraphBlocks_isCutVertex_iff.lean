-- Prove2me | solution 1 for GraphBlocks.isCutVertex_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:26:56.668418+00:00
-- url     : https://prove2.me/submissions/409b5f84-9544-42e1-be71-caf19074a604

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_6f.hex_9c.Thm_GraphBlocks_rtg_reachable
public import Theorems.hex_11.hex_7c.Thm_GraphBlocks_induce_reachable_iff
public import Theorems.hex_6c.hex_cb.Thm_GraphBlocks_three_le_ncard_of_mem
public import Theorems.hex_92.hex_ac.Thm_GraphBlocks_isNonseparable_iff
public import Theorems.hex_9f.hex_f8.Thm_GraphBlocks_IsNonseparable_sconn
public import Theorems.hex_cc.hex_93.Thm_GraphBlocks_isNonseparable_pair
public import Theorems.hex_45.hex_b4.Thm_GraphBlocks_exists_block_aux
public import Theorems.hex_49.hex_27.Thm_GraphBlocks_IsBlock_exists_ne
public import Theorems.hex_14.hex_19.Thm_GraphBlocks_not_rtg_of_blocks
public import Theorems.hex_9d.hex_aa.Thm_ErdosRubinTaylor_SConn_rtg
public import Theorems.hex_dc.hex_e5.Thm_ErdosRubinTaylor_rtg_mono


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
namespace GraphBlocks
theorem _root_.solution [Finite V] (v : V) :
    IsCutVertex G v ↔ ∃ B B' : Set V, IsBlock G B ∧ IsBlock G B' ∧ B ≠ B' ∧ v ∈ B ∧ v ∈ B' := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, hnr⟩
    by_contra hno
    push Not at hno
    have hone : ∀ B B' : Set V, IsBlock G B → IsBlock G B' → v ∈ B → v ∈ B' → B = B' :=
      fun B B' hB hB' hvB hvB' => by_contra fun h => hno B B' hB hB' h hvB hvB'
    have hN : ∀ n m, G.Adj v n → G.Adj v m → Relation.ReflTransGen (adjIn G {v}ᶜ) n m := by
      intro n m hn hm
      obtain ⟨Bn, hBn, hsn⟩ := exists_block_aux (isNonseparable_pair hn)
      obtain ⟨Bm, hBm, hsm⟩ := exists_block_aux (isNonseparable_pair hm)
      have hvn : v ∈ Bn := hsn (Set.mem_insert _ _)
      have hnB : n ∈ Bn := hsn (Set.mem_insert_of_mem _ rfl)
      have hmB : m ∈ Bn := by
        rw [hone Bn Bm hBn hBm hvn (hsm (Set.mem_insert _ _))]
        exact hsm (Set.mem_insert_of_mem _ rfl)
      by_cases hnm : n = m
      · subst hnm; exact .refl
      · have h3 := three_le_ncard_of_mem hvn hnB hmB (G.ne_of_adj hn) (G.ne_of_adj hm) hnm
        exact rtg_mono (fun x hx => hx.2) (((isNonseparable_iff.1 hBn.1).2 v hvn h3).rtg
          ⟨hnB, (G.ne_of_adj hn).symm⟩ ⟨hmB, (G.ne_of_adj hm).symm⟩)
    have key : ∀ x y (p : G.Walk x y), y ≠ v →
        (x ≠ v → Relation.ReflTransGen (adjIn G {v}ᶜ) x y) ∧
        (x = v → ∀ n, G.Adj v n → Relation.ReflTransGen (adjIn G {v}ᶜ) n y) := by
      intro x y p
      induction p with
      | nil => exact fun hy => ⟨fun _ => .refl, fun hx => absurd hx hy⟩
      | @cons x c y h p ih =>
        intro hy
        obtain ⟨ih1, ih2⟩ := ih hy
        refine ⟨fun hx => ?_, fun hx n hn => ?_⟩
        · by_cases hc : c = v
          · subst hc; exact ih2 rfl x h.symm
          · exact .head ⟨hx, hc, h⟩ (ih1 hc)
        · subst hx
          exact (hN n c hn h).trans (ih1 (G.ne_of_adj h).symm)
    obtain ⟨p⟩ := hab
    exact hnr ((induce_reachable_iff _ _).2 ((key a b p hb).1 ha))
  · rintro ⟨B, B', hB, hB', hne, hvB, hvB'⟩
    obtain ⟨a, haB, hav⟩ := hB.exists_ne hB' hne hvB'
    obtain ⟨b, hbB', hbv⟩ := hB'.exists_ne hB (Ne.symm hne) hvB
    refine ⟨⟨a, hav⟩, ⟨b, hbv⟩, ?_, fun h => ?_⟩
    · exact (rtg_reachable (hB.1.sconn.rtg haB hvB)).trans
        (rtg_reachable (hB'.1.sconn.rtg hvB' hbB'))
    · exact not_rtg_of_blocks hB hB' hne hvB hvB' haB hav hbB' hbv
        ((induce_reachable_iff _ _).1 h)
end GraphBlocks
