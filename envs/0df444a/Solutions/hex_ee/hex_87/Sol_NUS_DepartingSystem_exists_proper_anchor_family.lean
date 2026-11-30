-- Prove2me | solution 1 for NUS.DepartingSystem.exists_proper_anchor_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:27:58.43083+00:00
-- url     : https://prove2.me/submissions/3aab28ef-7484-4a6b-9ade-7bb450feef76

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_1d.hex_16.Thm_NUS_properConfiguration_multiset
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace DepartingSystem
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {V : Type*}
    [Fintype V] [DecidableEq V] {B : LiveBlocks n V}
    (D : DepartingSystem P B) (i : V) :
    ∃ F : Finset (Configuration V),
      F.card = (D.properTypes i).card ∧
      Set.InjOn Configuration.j (F : Set (Configuration V)) ∧
      Set.InjOn Configuration.τ (F : Set (Configuration V)) ∧
      ∀ (T : Finset V) (c : Configuration V), c ∈ F → Hits T c →
        ∃ j : OtherLabel i, j ∈ D.properLabels i ∧ j.1 ∈ T ∧
          ∃ u ∈ T, u ∈ D.liveType (anchorPair i j) := by
  classical
  let Types := D.properTypes i
  have hex : ∀ t : ↥Types, ∃ j : OtherLabel i,
      j ∈ D.properLabels i ∧ D.liveType (anchorPair i j) = t.1 := by
    intro t
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp t.2
    exact ⟨j, hj, heq⟩
  choose sel hselP hsel using hex
  have hselinj : Function.Injective sel := by
    intro t u htu
    apply Subtype.ext
    rw [← hsel t, ← hsel u, htu]
  have hproper : ∀ t : ↥Types,
      IsProperDeparture i (sel t).1 (D.liveType (anchorPair i (sel t))) := by
    intro t
    simpa only [DepartingSystem.properLabels, Finset.mem_filter, Finset.mem_univ,
      true_and] using hselP t
  let cf : ↥Types → Configuration V := fun t =>
    properConfiguration (sel t).1 (D.liveType (anchorPair i (sel t)))
      (hproper t).2.1 (hproper t).2.2
  have hcfinj : Function.Injective cf := by
    intro t u htu
    apply hselinj
    apply Subtype.ext
    exact congrArg Configuration.j htu
  let F : Finset (Configuration V) := Finset.univ.map ⟨cf, hcfinj⟩
  refine ⟨F, by simp [F, Types], ?_, ?_, ?_⟩
  · intro c hc d hd hcd
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hd
    exact congrArg cf (hselinj (Subtype.ext hcd))
  · intro c hc d hd hcd
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hd
    apply congrArg cf
    apply Subtype.ext
    have he := congrArg (Sym2.equivMultiset V) hcd
    have ht := properConfiguration_multiset (sel t).1
      (D.liveType (anchorPair i (sel t))) (hproper t).2.1 (hproper t).2.2
    have hu := properConfiguration_multiset (sel u).1
      (D.liveType (anchorPair i (sel u))) (hproper u).2.1 (hproper u).2.2
    have hv := congrArg Subtype.val (ht.symm.trans (he.trans hu))
    simpa [hsel t, hsel u] using hv
  · intro T c hc hhit
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hc
    refine ⟨sel t, hselP t, hhit.1, ?_⟩
    obtain ⟨u, huT, huτ⟩ := hhit.2
    refine ⟨u, huT, ?_⟩
    have hm := properConfiguration_multiset (sel t).1
      (D.liveType (anchorPair i (sel t))) (hproper t).2.1 (hproper t).2.2
    have hu' : u ∈ ((Sym2.equivMultiset V) (cf t).τ : Multiset V) :=
      (mem_equivMultiset_iff u _).mpr huτ
    rwa [congrArg Subtype.val hm] at hu'
end DepartingSystem
end NUS
