-- Prove2me | solution 2 for PI.OmLocU.SdB.b_int_of_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:07:57.360817+00:00
-- url     : https://prove2.me/submissions/667e5f90-ef5d-4e93-9d18-40e391be4a33

import Mathlib
import Definitions.hex_c0.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_TraceEqAdd
import Definitions.hex_00.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SdVolHOfPi
import Definitions.hex_f9.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_BHRSmulRight
import Theorems.hex_d0.hex_ae.Thm_PI_OmLocU_SdB_b_fg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9d.hex_98.Thm_PI_OmLocU_SdB_b_sc_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU PI.VolStabSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU.SdB
theorem _root_.solution {a : Fv F v} (ha : sc (E := E) v a ∈ OEv (E := E) v) : a ∈ v.adicCompletionIntegers F := by
  have hfg : (Subalgebra.toSubmodule (bAlg (E := E) v)).FG := b_fg v
  have hi : IsIntegral (v.adicCompletionIntegers F) (sc (E := E) v a) :=
    IsIntegral.of_mem_of_fg (bAlg (E := E) v) hfg _ ha
  let f : Fv F v →ₐ[v.adicCompletionIntegers F] Fv F v ⊗[F] E :=
    (Algebra.ofId (Fv F v) (Fv F v ⊗[F] E)).restrictScalars (v.adicCompletionIntegers F)
  have hfa : f a = sc (E := E) v a := by rw [b_sc_eq]; rfl
  rw [← hfa] at hi
  have hi' := (isIntegral_algHom_iff f (algebraMap (Fv F v) (Fv F v ⊗[F] E)).injective).1 hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  rw [← hy]
  exact y.2
end PI.OmLocU.SdB
