-- Prove2me | Theorems.hex_0a.hex_08.Thm_GlobalTheory_MatrixCoeffAgree_hasDerivAt_zero_of_smoothVec
-- name    : GlobalTheory.MatrixCoeffAgree.hasDerivAt_zero_of_smoothVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:16:52.752932+00:00
-- url     : https://prove2.me/theorems/0a0816ea-0e65-5dd3-9dc8-4a5bb0076b28
-- title:
--   Matrix Coeff Agree: has Deriv At zero of smooth Vec
-- statement:
--   The Matrix Coeff Agree construction uses the has Deriv At zero of smooth Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmoothIntertwinerExtension.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmoothIntertwinerExtension.lean#L46-L54

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_PolarJmConjTranspose
import Definitions.hex_fa.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothIntertwinerExtension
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
open GlobalTheory GlobalTheory.MatrixCoeffAgree
open scoped ContDiff
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.MatrixCoeffAgree.hasDerivAt_zero_of_smoothVec {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {σ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E)} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieSet ε) {z : E}
    (hz : Formalism.L2.Theta.SmoothVec (lieSet ε) σ z) :
    HasDerivAt (fun s : ℝ => σ (NormedSpace.exp (s • X)) z) (dRep σ X z) 0 := by sorry
