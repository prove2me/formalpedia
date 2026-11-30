-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafInjGeo_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:39:49.121056+00:00
-- url     : https://prove2.me/submissions/e6e9c6ab-0532-4862-a345-30d322b89736

import Definitions.hex_6a.hex_6f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSheafCut
import Definitions.hex_4e.hex_0f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafInjGeoPf
import Theorems.hex_ff.hex_4a.Thm_LateralTheory_CohomologicalPurity_injGeo_mem
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution : LeafInjGeo := by
  intro X' X Z f _ ι' ι _ hp U hU T y₁ y₂ hy
  classical
  let p : T ⟶ pullback f f := pullback.lift y₁ y₂ hy
  let W : T.Opens := p ⁻¹ᵁ (pullback.diagonal f).opensRange
  let V : T.Opens := (y₁ ≫ f) ⁻¹ᵁ U
  have hW : ∀ (O : T.Opens), O ≤ W → O.ι ≫ y₁ = O.ι ≫ y₂ := by
    intro O hO
    have H : Set.range (O.ι ≫ p) ⊆ Set.range (pullback.diagonal f) := by
      rintro _ ⟨t, rfl⟩
      have := hO (show O.ι t ∈ O by rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]; exact ⟨t, rfl⟩)
      simpa [W] using this
    have hl := IsOpenImmersion.lift_fac (pullback.diagonal f) (O.ι ≫ p) H
    have a1 : O.ι ≫ y₁ = (O.ι ≫ p) ≫ pullback.fst f f := by simp only [p, Category.assoc, pullback.lift_fst]
    have a2 : O.ι ≫ y₂ = (O.ι ≫ p) ≫ pullback.snd f f := by simp only [p, Category.assoc, pullback.lift_snd]
    rw [a1, a2, ← hl, Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
  let O : T → T.Opens := fun τ => if (y₁ ≫ f) τ ∈ (U : Set X) then V else W
  have hO : ∀ τ, O τ ≤ W ∨ O τ ≤ V := by
    intro τ; simp only [O]; split_ifs
    · exact Or.inr le_rfl
    · exact Or.inl le_rfl
  have hcov : ∀ τ, τ ∈ O τ := by
    intro τ; simp only [O]; split_ifs with h
    · simpa [V] using h
    · have h' : (y₁ ≫ f) τ ∈ Set.range ι := by
        have : (y₁ ≫ f) τ ∉ (Set.range ι)ᶜ := by rw [← hU]; exact h
        simpa using this
      have hq : (pullback.fst f f ≫ f) (p τ) ∈ Set.range ι := by
        have : p ≫ pullback.fst f f ≫ f = y₁ ≫ f := by simp only [p, pullback.lift_fst_assoc]
        rw [← this] at h'; simpa using h'
      simpa [W] using injGeo_mem f ι' ι hp (p τ) hq
  refine ⟨Sieve.generate (Presieve.ofArrows (fun τ => (O τ).toScheme) (fun τ => (O τ).ι)),
    Precoverage.generate_mem_toGrothendieck ((Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).2 ?_), ?_⟩
  · refine ⟨fun τ => ⟨τ, ?_⟩, fun τ => inferInstance⟩
    exact ⟨⟨τ, hcov τ⟩, rfl⟩
  · rintro Y g ⟨Y', h, _, ⟨τ⟩, rfl⟩
    rcases hO τ with h1 | h1
    · left
      simp only [Category.assoc, hW _ h1]
    · right
      refine ⟨h ≫ (y₁ ≫ f).resLE U (O τ) h1, ?_⟩
      simp [Scheme.Hom.resLE_comp_ι]
end LateralTheory.CohomologicalPurity
