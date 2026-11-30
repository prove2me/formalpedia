-- Prove2me | Theorems.hex_11.hex_17.Thm_GlobalTheory_CompanionTheory_UnitFL_exists_twConj_eq
-- name    : GlobalTheory.CompanionTheory.UnitFL.exists_twConj_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:13:53.156928+00:00
-- url     : https://prove2.me/theorems/11175d24-9af5-55d8-b49e-2f58a981ee59
-- title:
--   Unit FL: exists tw Conj eq
-- statement:
--   The Unit FL construction uses the exists tw Conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L246-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L246-L292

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

theorem GlobalTheory.CompanionTheory.UnitFL.exists_twConj_eq (hA2 : A2) (hA3 : A3) (hun : IsUnramifiedLoc k E) (σ : E ≃ₐ[k] E)
    (hgen : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) {n : ℕ} (δ h c : GL (Fin n) E)
    (γ : GL (Fin n) k) (hγ : IsRegSemisimple γ) (hN : normGL σ δ = h * incl γ * h⁻¹)
    (hc : PolyIn ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) c)
    (hci : PolyIn ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) c⁻¹)
    (hcN : normGL σ c = incl γ) :
    ∃ z : GL (Fin n) E,
      Commute (z : Matrix (Fin n) (Fin n) E) (incl γ : GL (Fin n) E) ∧
        twConj (sigmaGL σ) (h * z) δ = c := by sorry
