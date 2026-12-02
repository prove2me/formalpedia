-- Prove2me | solution 1 for GlobalTheory.Pass.LocDirect.lenMod_span_sUnion_le_of_directed
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:29:10.144154+00:00
-- url     : https://prove2.me/submissions/56ecea8c-a88a-4904-97e3-4d33440b5433

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Mathlib.RingTheory.Length
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Formalism.MainNotions

private theorem lenMod_eq_height_map {O M : Type} [CommRing O] [AddCommGroup M]
    [Module O M] (S H : Submodule O M) :
    BlochKatoDuality.lenMod S H = Order.height (S.map H.mkQ) := by
  let f := H.mkQ.comp (S ⊔ H).subtype
  have hk : LinearMap.ker f = H.comap (S ⊔ H).subtype := by
    simp only [f, LinearMap.ker_comp, Submodule.ker_mkQ]
  have hr : LinearMap.range f = S.map H.mkQ := by
    simp only [f, LinearMap.range_comp, Submodule.range_subtype, Submodule.map_sup,
      Submodule.mkQ_map_self, sup_bot_eq]
  unfold BlochKatoDuality.lenMod
  rw [← hk, f.quotKerEquivRange.length_eq, Module.length_submodule, hr]

theorem solution : ∀ {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
    (S : Set (Set M)) (H : Submodule O M) (N : ℕ∞),
    (∀ A ∈ S, ∀ B ∈ S, ∃ C ∈ S, A ⊆ C ∧ B ⊆ C) →
    (∀ A ∈ S, BlochKatoDuality.lenMod (Submodule.span O A) H ≤ N) →
    BlochKatoDuality.lenMod (Submodule.span O (⋃₀ S)) H ≤ N := by
  intro O M _ _ _ S H N hdir h
  classical
  simp only [lenMod_eq_height_map] at h ⊢
  by_cases hN : N = ⊤
  · simp [hN]
  by_cases hS : S.Nonempty
  · have : Nonempty S := hS.to_subtype
    let P (A : S) := (Submodule.span O A.val).map H.mkQ
    have hsup : (⨆ A : S, Order.height (P A)) < ⊤ :=
      lt_of_le_of_lt (iSup_le fun A => h A.val A.property) (lt_top_iff_ne_top.mpr hN)
    obtain ⟨A₀, hA₀⟩ := ENat.exists_eq_iSup_of_lt_top hsup
    have hmax (A : S) : Order.height (P A) ≤ Order.height (P A₀) := by
      rw [hA₀]
      exact le_iSup (fun A : S => Order.height (P A)) A
    have hbound : Order.height (P A₀) ≤ N := h A₀.val A₀.property
    have hle : (Submodule.span O (⋃₀ S)).map H.mkQ ≤ P A₀ := by
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      intro x hx
      obtain ⟨A, hAS, hxA⟩ := Set.mem_sUnion.mp hx
      obtain ⟨C, hCS, hAC, hA₀C⟩ := hdir A hAS A₀.val A₀.property
      let C' : S := ⟨C, hCS⟩
      have hsub : P A₀ ≤ P C' := Submodule.map_mono (Submodule.span_mono hA₀C)
      have heq : P C' = P A₀ := by
        apply le_antisymm _ hsub
        by_contra hn
        have hlt : P A₀ < P C' := lt_of_le_not_ge hsub hn
        have hh := Order.height_strictMono hlt
          (lt_of_le_of_lt hbound (lt_top_iff_ne_top.mpr hN))
        exact (not_lt_of_ge (hmax C')) hh
      change H.mkQ x ∈ P A₀
      rw [← heq]
      exact Submodule.mem_map.mpr ⟨x, Submodule.subset_span (hAC hxA), rfl⟩
    exact (Order.height_mono hle).trans hbound
  · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    simp [hS0]

#check solution
#print axioms solution
