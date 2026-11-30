-- Prove2me | Theorems.hex_1c.hex_b8.Thm_GlobalTheory_CompanionTheory_UnitFL_PolyIn_comm
-- name    : GlobalTheory.CompanionTheory.UnitFL.PolyIn.comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:19:28.805709+00:00
-- url     : https://prove2.me/theorems/1cb87893-7e5e-5c9c-83b0-c1377d3bc908
-- title:
--   Poly In: comm
-- statement:
--   The Poly In construction uses the comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L218-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L218-L224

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

theorem GlobalTheory.CompanionTheory.UnitFL.PolyIn.comm {n : ℕ} {Γ : Matrix (Fin n) (Fin n) E} {a b : GL (Fin n) E}
    (ha : PolyIn Γ a) (hb : PolyIn Γ b) : Commute a b := by sorry
