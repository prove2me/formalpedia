-- Prove2me | Theorems.hex_1f.hex_7d.Thm_GlobalTheory_CompanionTheory_UnitFL_PolyIn_sigma
-- name    : GlobalTheory.CompanionTheory.UnitFL.PolyIn.sigma
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:13:45.968783+00:00
-- url     : https://prove2.me/theorems/1f7dca65-01ab-5c80-a544-4fa2d11a732d
-- title:
--   Poly In: sigma
-- statement:
--   The Poly In construction uses the sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L226-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L226-L231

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

theorem GlobalTheory.CompanionTheory.UnitFL.PolyIn.sigma {n : ℕ} (σ : E ≃ₐ[k] E) {Γ : Matrix (Fin n) (Fin n) E} (hΓ : Γ.map σ = Γ)
    {a : GL (Fin n) E} (ha : PolyIn Γ a) : PolyIn Γ (sigmaGL σ a) := by sorry
