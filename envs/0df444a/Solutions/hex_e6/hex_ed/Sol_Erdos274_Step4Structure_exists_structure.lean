-- Prove2me | solution 1 for Erdos274.Step4Structure.exists_structure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:39.81307+00:00
-- url     : https://prove2.me/submissions/69d904bb-fbb9-4221-8b34-e0d92e763fc3

module
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
public import Mathlib.GroupTheory.Sylow
public import Definitions.hex_f6.hex_19.Def_Erdos274_KnownCases_Solvable_Step4Structure
public import Theorems.hex_93.hex_b0.Thm_Erdos274_Step4Structure_le_of_isPGroup_of_not_dvd_index

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Structure
open CyclotomicBlock
universe u
variable {G : Type u} [Group G] [Finite G]
namespace Erdos274.Step4Structure
theorem _root_.solution {p : ℕ} [hp : Fact p.Prime] (hpG : p ∣ Nat.card G) :
    ∃ F : Subgroup G, F.Normal ∧ F ≠ ⊥ ∧ IsPResidual p F := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  set F := Subgroup.normalClosure ((P : Subgroup G) : Set G) with hFdef
  have hPF : (P : Subgroup G) ≤ F := Subgroup.subset_normalClosure
  refine ⟨F, inferInstance, fun h ↦ P.ne_bot_of_dvd_card hpG (eq_bot_iff.mpr (h ▸ hPF)), ?_⟩
  intro N hNn hN
  -- every conjugate of `P` lies in `N`
  have hconj : Group.conjugatesOfSet ((P : Subgroup G) : Set G) ⊆ N.map F.subtype := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨c, rfl⟩ := isConj_iff.mp hxy
    have hyF : c * x * c⁻¹ ∈ F :=
      Subgroup.normalClosure_normal.conj_mem x (hPF hx) c
    set T : Subgroup F := ((P : Subgroup G).map (MulAut.conj c).toMonoidHom).subgroupOf F
    have hT : IsPGroup p T :=
      (P.isPGroup'.map _).comap_of_injective F.subtype F.subtype_injective
    have hmem : (⟨c * x * c⁻¹, hyF⟩ : F) ∈ T := by
      rw [Subgroup.mem_subgroupOf]
      exact ⟨x, hx, rfl⟩
    exact ⟨_, le_of_isPGroup_of_not_dvd_index hT hN hmem, rfl⟩
  have hFN : F ≤ N.map F.subtype := (Subgroup.closure_le _).mpr hconj
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨w, hw, hwz⟩ := hFN z.2
  rwa [Subtype.ext hwz] at hw
end Erdos274.Step4Structure
