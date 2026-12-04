-- Prove2me | solution 1 for GlobalTheory.ExtCharInt.locallyIntegrable_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:08.033151+00:00
-- url     : https://prove2.me/submissions/c0b300ce-4075-4313-970f-07c898442d13

import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_16.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyIntegrableSnd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_2f.hex_fe.Thm_GlobalTheory_DSSU_borelSpace_SUJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar)
noncomputable section
open GlobalTheory GlobalTheory.ExtCharInt
attribute [local instance] GlobalTheory.SqIntSU.circleBorelMS GlobalTheory.SqIntSU.circleBorelSpace GlobalTheory.SqIntSU.circleHaar_isHaar
  GlobalTheory.SqIntSU.circleHaar_finite GlobalTheory.SqIntSU.locallyCompact_special GlobalTheory.SqIntSU.secondCountable_special
  GlobalTheory.SqIntSU.sigmaCompact_special GlobalTheory.DSSU.borelSpace_SUJ
namespace GlobalTheory.ExtCharInt
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (μ' : Measure (SUJ ε)) [SFinite μ'] (Θ' : SUJ ε → ℂ)
    (h : LocallyIntegrable Θ' μ') :
    LocallyIntegrable (fun p : Circle × SUJ ε => Θ' p.2) (circleHaar.prod μ') := by
  intro x
  obtain ⟨U, hU, hi⟩ := h x.2
  refine ⟨Set.univ ×ˢ U, prod_mem_nhds Filter.univ_mem hU, ?_⟩
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
  exact hi.comp_snd circleHaar
end GlobalTheory.ExtCharInt
