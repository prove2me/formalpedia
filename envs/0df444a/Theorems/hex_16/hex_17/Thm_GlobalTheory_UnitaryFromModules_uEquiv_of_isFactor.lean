-- Prove2me | Theorems.hex_16.hex_17.Thm_GlobalTheory_UnitaryFromModules_uEquiv_of_isFactor
-- name    : GlobalTheory.UnitaryFromModules.uEquiv_of_isFactor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:10.101077+00:00
-- url     : https://prove2.me/theorems/1617c01a-16bb-5d56-acf7-6b6fe47e96b0
-- title:
--   Unitary From Modules: u Equiv of is Factor
-- statement:
--   The Unitary From Modules construction uses the u Equiv of is Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFactorEquivalence.lean#L23-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryFactorEquivalence.lean#L23-L38

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectorsStatement
import Definitions.hex_b5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothIntertwinerExtensionStatement
import Definitions.hex_28.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IrreducibleKStableFiniteSubspaceStatement
import Definitions.hex_25.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNonzeroKFiniteStatement
import Definitions.hex_6b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerNonzeroOnGeneratingSetStatement
import Definitions.hex_af.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoundedIntertwinerSchurStatement
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorEquivalence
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
open GlobalTheory GlobalTheory.UnitaryFromModules

theorem GlobalTheory.UnitaryFromModules.uEquiv_of_isFactor : GlobalTheory.Published.HarishChandraAnalyticity → ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)), IsIrrAdm ε ρ → IsURepOn (UJset ε) ρ → IsIrrAdm ε π → IsURepOn (UJset ε) π → ∀ Z, IsFactor ε ρ Z (kFinVec ε ρ) π → UEquiv ε π ρ := by sorry
