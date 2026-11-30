-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.SelfDual.perp_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:39:08.228403+00:00
-- url     : https://prove2.me/submissions/1fe72788-cad1-4777-bcfb-ba4d2b70b2c9

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_5b.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AnnihilatorOfAnnihilatorLeStatement
import Definitions.hex_64.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHI
import Definitions.hex_ee.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDual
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
theorem _root_.solution {c : F} (hc : c ≠ 0) : perp (fun x y => ψ (x * y)) (lat c : Set (A F)) =
    (fun x => algebraMap F (A F) c⁻¹ * x) '' (MG ψ : Set (A F)) := by
  have hcc : algebraMap F (A F) c * algebraMap F (A F) c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  ext y
  constructor
  · intro hy
    refine ⟨algebraMap F (A F) c * y, fun z hz => ?_, ?_⟩
    · have h : ψ (algebraMap F (A F) c * z * y) = 1 := hy _ ⟨z, hz, rfl⟩
      show ψ (z * (algebraMap F (A F) c * y)) = 1
      rwa [mul_left_comm, ← mul_assoc]
    · show algebraMap F (A F) c⁻¹ * (algebraMap F (A F) c * y) = y
      rw [← mul_assoc, mul_comm (algebraMap F (A F) c⁻¹), hcc, one_mul]
  · rintro ⟨m, hm, rfl⟩ _ ⟨z, hz, rfl⟩
    have h : ψ (z * m) = 1 := hm z hz
    show ψ (AddMonoidHom.mulLeft (algebraMap F (A F) c) z * (algebraMap F (A F) c⁻¹ * m)) = 1
    have e : AddMonoidHom.mulLeft (algebraMap F (A F) c) z * (algebraMap F (A F) c⁻¹ * m) = z * m := by
      show algebraMap F (A F) c * z * (algebraMap F (A F) c⁻¹ * m) = z * m
      calc _ = (algebraMap F (A F) c * algebraMap F (A F) c⁻¹) * (z * m) := by ring
        _ = z * m := by rw [hcc, one_mul]
    rw [e, h]
end GlobalTheory.CompanionTheory.SW.Core.SelfDual
