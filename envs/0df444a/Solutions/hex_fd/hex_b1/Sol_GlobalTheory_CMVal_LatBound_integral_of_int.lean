-- Prove2me | solution 1 for GlobalTheory.CMVal.LatBound.integral_of_int
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:29:26.141461+00:00
-- url     : https://prove2.me/submissions/4129c80f-973c-47cc-a0c3-2ac40282072d

import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_72.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLattice
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Mathlib
import Mathlib.Tactic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatBound
variable {E : Type} [Field E] [NumberField E]
theorem _root_.solution (b : 𝓞 E) (w : HeightOneSpectrum (𝓞 E)) :
    (algebraMap E (Af E) (algebraMap (𝓞 E) E b)) w ∈ w.adicCompletionIntegers E  := by
  simp only [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
  have h : ((algebraMap E (Af E)) ((algebraMap (𝓞 E) E) b)) w = (((algebraMap (𝓞 E) E b : E)) : w.adicCompletion E) := rfl
  rw [h]
  first
    | (rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact w.valuation_le_one b)
    | (simp only [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation]; exact w.valuation_le_one b)
    | (have := w.valuation_le_one (K := E) b; simpa [Valued.valuedCompletion_apply, Valued.extension_extends] using this)
    | exact?

