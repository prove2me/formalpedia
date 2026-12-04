-- Prove2me | Theorems.hex_2a.hex_59.Thm_PositivityTheory_RgJS_RankinSelbergUnitary_core
-- name    : PositivityTheory.RgJS.RankinSelbergUnitary.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:10.625526+00:00
-- url     : https://prove2.me/theorems/2a592219-898d-572d-975b-3b6448ae5ba2
-- title:
--   Rankin Selberg Unitary: core
-- statement:
--   The Rankin Selberg Unitary construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/ConjugateAnalyticity/RankinSelbergUnitaryOfPole.lean#L79-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/ConjugateAnalyticity/RankinSelbergUnitaryOfPole.lean#L79-L147

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_a2.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_ConjugateAnalyticity_RankinSelbergUnitaryOfPole
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.RankinSelbergUnitary
open Classical

theorem PositivityTheory.RgJS.RankinSelbergUnitary.core (hR : RSPole) {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] (a b : ℕ) (ρ : CuspSub E a)
    (ρ' : CuspSub E b) (u : ℝ) (hb : 1 ≤ b) (hab : b ≤ a) (hn : GlobalTheory.DiscSpec.IsNormalised ρ)
    (hn' : GlobalTheory.DiscSpec.IsNormalised ρ') :
    ∃ S₀ : Finset (HeightOneSpectrum (𝓞 E)), ∀ S, S₀ ⊆ S → ∀ (α : Off E S → Fin a → ℂˣ) (β : Off E S → Fin b → ℂˣ),
      SatOff (CG.mk ρ) S α → SatOff (CG.mk ρ') S β → ∃ (G : ℂ → ℂ) (σ₀ : ℝ), (∀ σ : ℝ, 0 < σ → AnalyticAt ℂ G σ) ∧
        ∀ σ : ℝ, σ₀ < σ → G σ = (if ((⟨a, CG.mk ρ⟩ : Σ a, CG E a) = ⟨b, CG.mk ρ'⟩ ∧ u = 0) then (σ : ℂ) - 1 else 1) *
          LS S α β ((σ : ℂ) + (u : ℂ) * Complex.I) := by sorry
