-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.SelfDual.perp_perp_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:39:53.309865+00:00
-- url     : https://prove2.me/submissions/27dc30a1-29e8-4d35-a710-ea531c6000d6

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_5b.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AnnihilatorOfAnnihilatorLeStatement
import Definitions.hex_64.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHI
import Definitions.hex_ee.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDual
import Theorems.hex_6c.hex_53.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_perp_MG_subset
import Theorems.hex_c5.hex_f9.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_perp_lat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups nonZeroDivisors Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.SelfDual
variable (F : Type) [Field F] [NumberField F]
variable {F}
variable {ψ : AddChar (A F) ℂ}
namespace GlobalTheory.CompanionTheory.SW.Core.SelfDual
theorem _root_.solution (hψ : IsStdChar F ψ) {c : F} (hc : c ≠ 0) :
    perp (fun x y => ψ (x * y)) (perp (fun x y => ψ (x * y)) (lat c : Set (A F))) ⊆
      (lat c : Set (A F)) := by
  rw [perp_lat hc]
  intro y hy
  have hcc : algebraMap F (A F) c * algebraMap F (A F) c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have h1 : algebraMap F (A F) c⁻¹ * y ∈ Oh F := by
    refine perp_MG_subset hψ fun m hm => ?_
    have h : ψ (algebraMap F (A F) c⁻¹ * m * y) = 1 := hy _ ⟨m, hm, rfl⟩
    show ψ (m * (algebraMap F (A F) c⁻¹ * y)) = 1
    rwa [mul_left_comm, ← mul_assoc]
  refine ⟨_, h1, ?_⟩
  show algebraMap F (A F) c * (algebraMap F (A F) c⁻¹ * y) = y
  rw [← mul_assoc, hcc, one_mul]
end GlobalTheory.CompanionTheory.SW.Core.SelfDual
