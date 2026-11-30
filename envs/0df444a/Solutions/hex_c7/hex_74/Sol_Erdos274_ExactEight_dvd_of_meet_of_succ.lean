-- Prove2me | solution 1 for Erdos274.ExactEight.dvd_of_meet_of_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:24.209795+00:00
-- url     : https://prove2.me/submissions/021a016b-8693-47a7-ae52-2524c2453ced

module
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
public import Definitions.hex_9c.hex_28.Def_Erdos274_KnownCases_Solvable_ExactEight
public import Theorems.hex_fc.hex_1b.Thm_Erdos274_ExactEight_transitive_or_dvd
public import Theorems.hex_2d.hex_88.Thm_Erdos274_Chamber_eq_of_meet_of_mul
public import Theorems.hex_b8.hex_ab.Thm_Erdos274_CyclotomicBlock_exists_conj_mem_of_not_dvd
public import Theorems.hex_0c.hex_75.Thm_Subgroup_PrimeNormalChain_map


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExactEight
open MulAction QuotientShadow SevenJoin Chamber CyclotomicBlock
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
namespace Erdos274.ExactEight
theorem _root_.solution {p : ℕ} [Fact p.Prime] (hres : IsPResidual p F) {j k : κ}
    {δ : G ⧸ F} (hj : loc C F j = p + 1) (hδj : δ ∈ shadow C F j) (hδk : δ ∈ shadow C F k) :
    p ∣ loc C F k ∨ (p + 1) ∣ loc C F k := by
  by_cases hpk : p ∣ loc C F k
  · exact Or.inl hpk
  right
  obtain ⟨S⟩ : Nonempty (Sylow p F) := inferInstance
  set Q' : Subgroup F := (S : Subgroup F)
  set Y₀ := (C.parts j).subgroupOf F
  set Y := (C.parts k).subgroupOf F
  have hQ' : IsPGroup p Q' := S.isPGroup'
  -- a conjugate `P` of `Q` inside `Y`
  obtain ⟨g, hg⟩ := CyclotomicBlock.exists_conj_mem_of_not_dvd hQ' hpk
  set P := Q'.map ((MulAut.conj g⁻¹ : F ≃* F) : F →* F)
  have hP : IsPGroup p P := hQ'.map _
  have hPY : P ≤ Y := by
    rintro _ ⟨x, hx, rfl⟩
    change g⁻¹ * x * g⁻¹⁻¹ ∈ Y
    rw [inv_inv]
    exact hg x hx
  -- `P` moves a coset of `Y₀`
  have hnt : ∃ x ∈ P, ∃ b : F, b * x * b⁻¹ ∉ Y₀ := by
    by_contra hall
    push Not at hall
    have hQc : Q' ≤ Y₀.normalCore := by
      intro x hx b
      have h := hall (g⁻¹ * x * g⁻¹⁻¹) ⟨x, hx, rfl⟩ (b * g)
      have e : b * g * (g⁻¹ * x * g⁻¹⁻¹) * (b * g)⁻¹ = b * x * b⁻¹ := by group
      rwa [e] at h
    have hcore : Y₀.normalCore = ⊤ := hres _ inferInstance
      fun h ↦ S.not_dvd_index (h.trans (Subgroup.index_dvd_of_le hQc))
    have htop : Y₀ = ⊤ := top_le_iff.mp (hcore ▸ Y₀.normalCore_le)
    have h1 : loc C F j = 1 := by
      change Y₀.index = 1
      rw [htop, Subgroup.index_top]
    have := (Fact.out : p.Prime).two_le
    omega
  rcases transitive_or_dvd hP hPY hj hnt with hmul | hdvd
  · -- the cells meet, so the parts coincide
    have hjk : j = k := eq_of_meet_of_mul C F hδj hδk fun f hf ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := hmul ⟨f, hf⟩
      exact ⟨a, ⟨Subgroup.mem_subgroupOf.mp ha, a.2⟩, b, ⟨Subgroup.mem_subgroupOf.mp hb, b.2⟩,
        congrArg Subtype.val hab⟩
    subst hjk
    rw [hj]
  · exact hdvd
end Erdos274.ExactEight
