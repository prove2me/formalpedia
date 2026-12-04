-- Prove2me | Theorems.hex_45.hex_68.Thm_GlobalTheory_star_eq_of_inv_UJset
-- name    : GlobalTheory.star_eq_of_inv_UJset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:00.241932+00:00
-- url     : https://prove2.me/theorems/4568aa98-e19d-5bfc-98bf-a28d16a4c7bc
-- title:
--   Global Theory: star eq of inv UJset
-- statement:
--   The Global Theory construction uses the star eq of inv UJset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BoundedIntertwinerSchur.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BoundedIntertwinerSchur.lean#L51-L60

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_52.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactUnitaryFiniteInvariantSubspaceStatement
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_8d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoundedIntertwinerSchur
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
open GlobalTheory

theorem GlobalTheory.star_eq_of_inv_UJset {n : ℕ} {ε : Fin n → Bool} {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] {σ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X)}
    (hσ : IsURepOn (UJset ε) σ) {g h : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε) (hh : h ∈ UJset ε)
    (hgh : g * h = 1) : star (σ g) = σ h := by sorry
