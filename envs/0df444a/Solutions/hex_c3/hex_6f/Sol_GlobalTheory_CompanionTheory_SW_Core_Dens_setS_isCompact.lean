-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.Dens.setS_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:32:10.232601+00:00
-- url     : https://prove2.me/submissions/a963c315-c756-4fdc-9898-23a3f3b71e35

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_2a.hex_e1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DenominatorPowerSummableStatement
import Definitions.hex_dd.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FourierCoefficientGrowthBoundStatement
import Definitions.hex_21.hex_45.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilOperatorIntegralInvarianceStatement
import Definitions.hex_a4.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDualStatement
import Definitions.hex_0f.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PositiveDefiniteDensityStatement
import Definitions.hex_09.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionWhittakerEquivariant
import Theorems.hex_d1.hex_6a.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_nat_inv_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.Dens
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.Core.Dens
theorem _root_.solution {a : ℕ} (ha : 0 < a) : IsCompact {x : A F | (a : A F) * x ∈ Oh F} := by
  have hc : IsCompact ((fun x : A F => algebraMap F (A F) (1 / (a : F)) * x) '' Oh F) :=
    ((GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F).2.2.2.1).image (continuous_const.mul continuous_id)
  convert hc using 1
  ext y
  constructor
  · intro hy
    exact ⟨(a : A F) * y, hy, by
      show algebraMap F (A F) (1 / (a : F)) * ((a : A F) * y) = y
      rw [← mul_assoc, nat_inv_mul ha, one_mul]⟩
  · rintro ⟨x, hx, rfl⟩
    show (a : A F) * _ ∈ Oh F
    rw [← mul_assoc, mul_comm (a : A F), nat_inv_mul ha, one_mul]
    exact hx
end GlobalTheory.CompanionTheory.SW.Core.Dens
