-- Prove2me | solution 1 for GlobalTheory.TiltInvariants.mk_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:53:12.773539+00:00
-- url     : https://prove2.me/submissions/98e010af-e383-4724-ad1f-83d8e56a608d

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_87.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMemCyclotomicLayerPrimeRpow
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_6e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTateMaximalIdealKillsFirstCohomologyStatement
import Definitions.hex_e2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerFixedIffMemCompletedIntegersStatement
import Definitions.hex_78.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfPowEqOneOfNormSubLtOne
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Theorems.hex_be.hex_13.Thm_GlobalTheory_RingBasics_mem_span_pow_OC
import Theorems.hex_02.hex_c4.Thm_SpanPowerIntegral_Bridge_RingBasics_mem_span_pow_OC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TiltInvariants
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TiltInvariants
theorem _root_.solution (x y : OC l) : Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) x =
    Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) y ↔
      ‖(x : PadicComplex l) - y‖ ≤ ‖(l : PadicComplex l)‖ := by
  have := @GlobalTheory.RingBasics.mem_span_pow_OC l _ 1 (x - y)
  rw [pow_one, pow_one] at this
  rw [Ideal.Quotient.eq, this]
  rfl
end GlobalTheory.TiltInvariants
