-- Prove2me | solution 1 for PI.OmLocU.SdB.b_int_of_sc
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:49:09.034722+00:00
-- url     : https://prove2.me/submissions/2089d0d4-bd21-466a-881a-ce0edd668fb3

import Definitions.hex_f9.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_BHRSmulRight
import Definitions.hex_00.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SdVolHOfPi
import Definitions.hex_c0.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_TraceEqAdd
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open PI PI.OmLocU PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU PI.VolStabSW
open scoped TensorProduct
end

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
theorem _root_.solution {a : Fv F v} (ha : sc (E := E) v a ∈ OEv (E := E) v) : a ∈ v.adicCompletionIntegers F  := by
  have gen : ∀ z ∈ OEv (E := E) v, IsIntegral (v.adicCompletionIntegers F) z := by
    intro z hz
    unfold Formalism.L2.SG.LocVol.OEv at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, _, rfl⟩ := hy
      have h1 : IsIntegral ℤ (x : E) := x.2
      obtain ⟨p, hp, h0⟩ := h1
      refine ⟨p.map (algebraMap ℤ (v.adicCompletionIntegers F)), hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have e : (algebraMap (v.adicCompletionIntegers F) (Fv F v ⊗[F] E)).comp (algebraMap ℤ (v.adicCompletionIntegers F))
          = (inclR (F := F) (Fv F v)).comp (algebraMap ℤ E) := RingHom.ext_int _ _
      rw [e, ← Polynomial.hom_eval₂, h0, map_zero]
    | zero => exact isIntegral_zero
    | add y z _ _ hy hz => exact hy.add hz
    | smul r y _ hy => exact hy.smul r
  have h := gen _ ha
  have e : sc (E := E) v a = algebraMap (Fv F v) (Fv F v ⊗[F] E) a := rfl
  rw [e] at h
  have h' : IsIntegral (v.adicCompletionIntegers F) a :=
    (isIntegral_algebraMap_iff (algebraMap (Fv F v) (Fv F v ⊗[F] E)).injective).mp h
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h'
  rw [← hy]
  exact y.2

