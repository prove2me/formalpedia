-- Prove2me | solution 1 for PositivityTheory.HtPt.Mc.coh_ops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:35:29.901113+00:00
-- url     : https://prove2.me/submissions/1f2a00e5-e314-4f31-b2f0-2a0418504e94

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_56.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_NearMemSpan
import Theorems.hex_56.hex_b7.Thm_PositivityTheory_HtPt_Mc_map_of_span
import Theorems.hex_7f.hex_0d.Thm_PositivityTheory_HtPt_Mc_coh_map
import Theorems.hex_65.hex_27.Thm_PositivityTheory_HtPt_Mc_vb_of_coh
import Theorems.hex_fd.hex_cc.Thm_PositivityTheory_HtPt_Mc_span_smul_fam
import Theorems.hex_49.hex_c8.Thm_PositivityTheory_HtPt_Mc_li_smul_fam
import Theorems.hex_a1.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Lat_IsCohOn_of_isVBOn
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mc
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
namespace PositivityTheory.HtPt.Mc
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (E' : Type) [AddCommGroup E'] [Module Ω E'] (L L' : Lat ξ E) (T : Set (Cpt ξ)), (∀ r V, L.IsVBOn T r V → L.IsCohOn T) ∧ (∀ φ : E →ₗ[Ω] E', L.IsCohOn T → (L.map φ).IsCohOn T) ∧ (L.IsCohOn T → L'.IsCohOn T → Lat.IsCohOn (fun p => L p ⊔ L' p : Lat ξ E) T) ∧ (∀ (r : ℕ) (V : Submodule Ω E) (a : Ω), a ≠ 0 → L.IsVBOn T r V → (L.scale a).IsVBOn T r V) ∧ (∀ (r : ℕ) (V : Submodule Ω E), L.IsCohOn T → (∀ p ∈ T, ∃ b : Fin r → E, Submodule.span Ω (Set.range b) = V ∧ L.IsFrameAt b p) → L.IsVBOn T r V) := by
  intro X Ω _ ξ E _ _ E' _ _ L L' T
  refine ⟨fun r V h => Lat.IsCohOn.of_isVBOn h, fun φ h => coh_map φ h, fun h h' p hp => ?_,
    fun r V a ha h p hp => ?_, fun r V h hb => vb_of_coh h hb⟩
  · obtain ⟨U, hU, n, g, hg⟩ := h p hp
    obtain ⟨U', hU', n', g', hg'⟩ := h' p hp
    refine ⟨U ⊓ U', ⟨hU, hU'⟩, n + n', Fin.append g g', fun q hq hqU => ?_⟩
    have e : Set.range (Fin.append g g') = Set.range g ∪ Set.range g' := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        induction i using Fin.addCases with
        | left i => exact Or.inl ⟨i, by simp⟩
        | right i => exact Or.inr ⟨i, by simp⟩
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨Fin.castAdd n' i, by simp⟩
        · exact ⟨Fin.natAdd n i, by simp⟩
    rw [e, Submodule.span_union, ← hg q hq hqU.1, ← hg' q hq hqU.2]
  · obtain ⟨U, hU, b, hV, hb⟩ := h p hp
    refine ⟨U, hU, fun i => a • b i, (span_smul_fam b ha).trans hV, fun q hq hqU =>
      ⟨li_smul_fam (hb q hq hqU).1 ha, ?_⟩⟩
    exact map_of_span _ (hb q hq hqU).2
end PositivityTheory.HtPt.Mc
