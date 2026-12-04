-- Prove2me | Theorems.hex_37.hex_92.Thm_GlobalTheory_CartanFinite_exists_scale
-- name    : GlobalTheory.CartanFinite.exists_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:14:58.72499+00:00
-- url     : https://prove2.me/theorems/37924498-cfa1-523e-a109-eba502919874
-- title:
--   Cartan Finite: exists scale
-- statement:
--   The Cartan Finite construction uses the exists scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCartanSystem.lean#L20-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCartanSystem.lean#L20-L52

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_53.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCartanSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CartanFinite
variable {n : ℕ}

theorem GlobalTheory.CartanFinite.exists_scale {G : Matrix (Fin n) (Fin n) ℂ} (hG : Gᴴ = G) {z : Fin n → ℂ} (hz : Function.Injective z)
    (h : (diagonal z)ᴴ * G * diagonal z = G) :
    ∃ d : Fin n → ℂ, (∀ a, d a ≠ 0) ∧ ∀ a b, ((diagonal d)ᴴ * G * diagonal d) a b ∈ ({0, 1, -1} : Finset ℂ) := by sorry
