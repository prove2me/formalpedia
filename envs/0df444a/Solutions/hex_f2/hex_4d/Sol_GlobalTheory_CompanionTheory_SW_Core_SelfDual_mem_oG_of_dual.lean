-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.SelfDual.mem_oG_of_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:03:53.68329+00:00
-- url     : https://prove2.me/submissions/0fa15283-4713-4ccc-8f23-95ecc7001e9f

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_5b.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AnnihilatorOfAnnihilatorLeStatement
import Definitions.hex_64.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHI
import Definitions.hex_ee.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDual
import Theorems.hex_0c.hex_80.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_oG_eq_closure
import Theorems.hex_86.hex_41.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_dinv_eq_closure
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
namespace GlobalTheory.CompanionTheory.SW.Core.SelfDual
theorem _root_.solution {b : F} (h : ∀ d ∈ dinv F, ∃ n : ℤ, Algebra.trace ℚ F (d * b) = n) :
    b ∈ oG F := by
  classical
  set e := integralBasis F with he
  have hmem : ∀ i, e.traceDual i ∈ dinv F := by
    intro i
    rw [dinv_eq_closure]
    exact AddSubgroup.subset_closure (Set.mem_range_self i)
  have hrepr : ∀ i, ∃ n : ℤ, e.repr b i = n := by
    intro i
    obtain ⟨n, hn⟩ := h _ (hmem i)
    refine ⟨n, ?_⟩
    have := Module.Basis.traceDual_repr_apply e.traceDual b i
    rw [Module.Basis.traceDual_traceDual, Algebra.traceForm_apply, mul_comm] at this
    rw [this, hn]
  rw [← e.sum_repr b, oG_eq_closure]
  refine sum_mem fun i _ => ?_
  obtain ⟨n, hn⟩ := hrepr i
  rw [hn, Int.cast_smul_eq_zsmul]
  exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) n
end GlobalTheory.CompanionTheory.SW.Core.SelfDual
