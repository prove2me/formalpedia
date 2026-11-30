-- Prove2me | solution 1 for PI.VolStabSW.DeterminantAdmissible.isBoxD_upd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:39:56.900116+00:00
-- url     : https://prove2.me/submissions/36a3ccd8-ff8f-4f11-a27f-241f022522a6

import Mathlib
import Definitions.hex_85.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DetAdmA
import Definitions.hex_01.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DetAdmB
import Theorems.hex_e8.hex_f8.Thm_PI_VolStabSW_DeterminantAdmissible_upd_self
import Theorems.hex_da.hex_4e.Thm_PI_VolStabSW_DeterminantAdmissible_upd_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW PI.VolStabSW.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
open Classical
namespace PI.VolStabSW.DeterminantAdmissible
theorem _root_.solution {D : ι → ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)}
    (hD : IsBoxD D) (c : ι) (v : HeightOneSpectrum (𝓞 F)) {C : Set (Fv F v)}
    (hC : IsClopen C ∧ IsCompact C) : IsBoxD (upd D c v C) := by
  classical
  refine ⟨fun c' w => ?_, ?_⟩
  · by_cases hc : c' = c
    · subst hc
      rw [upd_self]
      by_cases hw : w = v
      · subst hw
        rw [Function.update_self]
        exact ⟨(hD.1 _ _).1.inter hC.1, (hD.1 _ _).2.inter_right hC.1.isClosed⟩
      · rw [Function.update_of_ne hw]
        exact hD.1 _ _
    · rw [upd_ne D c v C hc]
      exact hD.1 _ _
  · filter_upwards [hD.2, eventually_cofinite_ne v] with w hw hwv c'
    by_cases hc : c' = c
    · subst hc
      rw [upd_self, Function.update_of_ne hwv]
      exact hw _
    · rw [upd_ne D c v C hc]
      exact hw c'
end PI.VolStabSW.DeterminantAdmissible
