-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.Dens.hs_alg_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:32:46.295968+00:00
-- url     : https://prove2.me/submissions/4efe63c1-6920-4fe7-87f8-ca42d5ed6153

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
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
theorem _root_.solution {N : ℕ} (hN : 0 < N) {c : F} (h : algebraMap F (A F) c ∈ Hs F N) :
    ∃ r : 𝓞 F, c = (N : F) * (r : F) := by
  obtain ⟨u, hu, he⟩ := h
  have hN' : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : algebraMap F (A F) (c / (N : F)) = u := by
    have : c / (N : F) = (1 / (N : F)) * c := by field_simp
    rw [this, map_mul, he, ← mul_assoc, nat_inv_mul hN, one_mul]
  have h3 : algebraMap F (A F) (c / (N : F)) ∈ Oh F := h2 ▸ hu
  obtain ⟨r, hr⟩ := ((GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F).2.2.2.2.2.2.1 _).1 h3
  exact ⟨r, by rw [hr]; field_simp⟩
end GlobalTheory.CompanionTheory.SW.Core.Dens
