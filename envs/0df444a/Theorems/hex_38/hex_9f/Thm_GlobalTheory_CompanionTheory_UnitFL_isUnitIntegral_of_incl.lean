-- Prove2me | Theorems.hex_38.hex_9f.Thm_GlobalTheory_CompanionTheory_UnitFL_isUnitIntegral_of_incl
-- name    : GlobalTheory.CompanionTheory.UnitFL.isUnitIntegral_of_incl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:14:10.385028+00:00
-- url     : https://prove2.me/theorems/389f1e1b-eb08-451d-94c7-dad9c179efb5
-- title:
--   Unit FL: is Unit Integral of incl
-- statement:
--   The Unit FL construction uses the is Unit Integral of incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L302-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L302-L322

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]

theorem GlobalTheory.CompanionTheory.UnitFL.isUnitIntegral_of_incl (hO : ∀ a : k, algebraMap k E a ∈ intO E ↔ a ∈ intO k) {n : ℕ}
    (γ : GL (Fin n) k) (h : IsUnitIntegral (incl γ : GL (Fin n) E)) : IsUnitIntegral γ := by sorry
