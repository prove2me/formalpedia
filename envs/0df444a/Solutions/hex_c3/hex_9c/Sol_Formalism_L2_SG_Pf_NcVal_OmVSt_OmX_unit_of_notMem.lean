-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.unit_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:15:49.593261+00:00
-- url     : https://prove2.me/submissions/35dabe24-7e58-4be5-b6d8-5f07e5dccd71

import Mathlib
import Definitions.hex_70.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OneMemOev
import Definitions.hex_4a.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVSDBwdHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
theorem _root_.solution (t : 𝓞 F) (ht : t ∉ v.asIdeal) :
    (algebraMap F (Fv F v) (t : F))⁻¹ ∈ v.adicCompletionIntegers F ∧ algebraMap F (Fv F v) (t : F) ≠ 0 := by
  have hv : Valued.v (algebraMap F (Fv F v) (t : F)) = (1 : WithZero (Multiplicative ℤ)) := by
    have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := v) (t : F)
    rw [show algebraMap F (Fv F v) (t : F) = ((t : F) : Fv F v) from rfl, this,
      HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl v t).2 ht
  refine ⟨?_, ?_⟩
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hv, inv_one]
  · intro h0
    rw [h0, map_zero] at hv
    exact zero_ne_one hv
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
