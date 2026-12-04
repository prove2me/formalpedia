-- Prove2me | Theorems.hex_35.hex_ca.Thm_GlobalTheory_CompanionTheory_CapelliGelfand_etr_eq_gelfVal_of_capelli
-- name    : GlobalTheory.CompanionTheory.CapelliGelfand.etr_eq_gelfVal_of_capelli
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:46:11.029489+00:00
-- url     : https://prove2.me/theorems/35caa733-7bb2-591d-8395-c02feeba1756
-- title:
--   Capelli Gelfand: etr eq gelf Val of capelli
-- statement:
--   The Capelli Gelfand construction uses the etr eq gelf Val of capelli property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceElementsActByGelfandValues.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceElementsActByGelfandValues.lean#L12-L38

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
import Definitions.hex_b7.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementCapelliRecursionStatement
import Definitions.hex_42.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementGelfandPolynomialFormulaStatement
import Definitions.hex_f3.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementsActByGelfandValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapelliGelfand

theorem GlobalTheory.CompanionTheory.CapelliGelfand.etr_eq_gelfVal_of_capelli :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (m : ℕ) (E : Fin (m + 1) → Fin (m + 1) → Module.End ℂ V)
      (χ : Fin (m + 1) → ℂ) (v : V), Formalism.REAL.GlRel E →
      (∀ Y : ℂ, Formalism.REAL.qdet E (Y + (((m + 1 : ℕ) : ℂ) - 1) / 2) v = Formalism.QuantumDeterminants.capP χ Y • v) →
      ∀ k : ℕ, Formalism.REAL.etr E k v = GlobalTheory.Dec.gelfVal χ k • v := by sorry
