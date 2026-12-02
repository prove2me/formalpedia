-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.levelGrp_finite_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T17:34:14.902332+00:00
-- url     : https://prove2.me/submissions/7be2a42f-e20b-4b46-9501-61b22ddca473

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_33.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CongruenceSubgroupOfFormAutomorphisms
import Theorems.hex_d7.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_modKer_finiteIndex
import Theorems.hex_ee.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_exists_of_mem_modKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] [Module.Finite ℤ Λ] (form : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ) (I : Ideal (𝓞 E)) (M A : ℕ), 0 < M → 0 < A → ∃ Γ : Subgroup (Λ ≃ₗ[𝓞 E] Λ), Γ ≤ autGrp form ∧ Γ.relIndex (autGrp form) ≠ 0 ∧ ∀ γ, γ ∈ Γ ↔ (∀ a b, form (γ a) (γ b) = form a b) ∧ (∀ a ∈ I • (⊤ : Submodule (𝓞 E) Λ), ∃ e, γ a = a + M • e) ∧ ∀ a, ∃ e, γ a = a + A • e := by
  intro E _ _ _ Λ _ _ _ form I M A hM hA
  refine ⟨levelGrp form I M A, fun γ h => h.1, ?_, fun γ => Iff.rfl⟩
  have hfin := modKer_finiteIndex (R := 𝓞 E) (L := Λ) (Nat.mul_pos hM hA)
  have hle : modKer (𝓞 E) Λ (M * A) ⊓ autGrp form ≤ levelGrp form I M A := by
    rintro γ ⟨hk, ha⟩
    refine ⟨ha, fun a _ => ?_, fun a => ?_⟩
    · obtain ⟨e, he⟩ := exists_of_mem_modKer hk a
      exact ⟨A • e, by rw [he, mul_smul]⟩
    · obtain ⟨e, he⟩ := exists_of_mem_modKer hk a
      exact ⟨M • e, by rw [he, mul_comm, mul_smul]⟩
  have h0 : (modKer (𝓞 E) Λ (M * A) ⊓ autGrp form).relIndex (autGrp form) ≠ 0 := by
    rw [Subgroup.inf_relIndex_right]
    exact Subgroup.FiniteIndex.index_ne_zero
  intro h
  have hd := Subgroup.relIndex_dvd_of_le_left (autGrp form) hle
  rw [h] at hd
  exact h0 (Nat.eq_zero_of_zero_dvd hd)
end GlobalTheory.CompanionTheory.Ar.Cusp
