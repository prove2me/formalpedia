-- Prove2me | solution 1 for Subgroup.normal_of_normal_subgroupOf_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:14.652958+00:00
-- url     : https://prove2.me/submissions/9f37683e-3285-4085-8611-3578465a6c41

module
public import Mathlib.GroupTheory.IndexNormal
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain

set_option autoImplicit true
@[expose] public section
public section
open Subgroup
universe u v
namespace Subgroup
theorem _root_.solution {G : Type u} [Group G] {L : Subgroup G}
    (h : (L.subgroupOf ⊤).Normal) : L.Normal := by
  constructor
  intro x hx y
  have := h.conj_mem ⟨x, Subgroup.mem_top x⟩
    (by simpa [Subgroup.mem_subgroupOf] using hx) ⟨y, Subgroup.mem_top y⟩
  simpa [Subgroup.mem_subgroupOf] using this
end Subgroup
