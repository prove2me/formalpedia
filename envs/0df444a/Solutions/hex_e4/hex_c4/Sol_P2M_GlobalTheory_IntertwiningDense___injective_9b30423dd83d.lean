-- Prove2me | solution 1 for P2M_GlobalTheory_IntertwiningDense___injective_9b30423dd83d
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:38.512246+00:00
-- url     : https://prove2.me/submissions/7979a8c6-2941-4d1c-88dd-03d9adec0fb1

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_7c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedKFiniteRestrictionStatement
import Definitions.hex_70.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedIntertwiningIntegralNonzero
import Theorems.hex_a8.hex_65.Thm_GlobalTheory_IntertwiningDense_eq_zero_of_K
import Theorems.hex_56.hex_b1.Thm_GlobalTheory_RealInd_mem_indFun_top
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.IntertwiningDense
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution (I : IndModule ε) : Function.Injective I.ι := by
  haveI : IsProbabilityMeasure (muK ε) := ⟨Measure.haarMeasure_self⟩
  intro a b hab
  have h0 : I.ι (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hn := I.model.norm_sq (a - b)
  rw [h0, norm_zero] at hn
  have hc : Continuous fun k : KG ε => ‖(a - b).1 k‖ ^ 2 :=
    (((mem_indFun_top.1 (a - b).2).1.comp continuous_subtype_val).norm.pow 2)
  have hK : ∀ k ∈ KG ε, (a - b).1 k = 0 := fun k hk => by
    by_contra hne
    have := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := muK ε) (x := ⟨k, hk⟩)
      (isClosed_tsupport _).isCompact (fun _ => by positivity) (by simpa using hne)
    linarith
  have := eq_zero_of_K (D := I.toDatum) (a - b).2 hK
  exact sub_eq_zero.1 (Subtype.ext this)
