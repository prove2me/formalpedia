-- Prove2me | Theorems.hex_35.hex_20.Thm_GlobalTheory_Jet_Germ_jets_vanish
-- name    : GlobalTheory.Jet.Germ.jets_vanish
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:28:53.2015+00:00
-- url     : https://prove2.me/theorems/3520c42c-3426-5625-a54b-eb5cb4df399f
-- title:
--   Germ: jets vanish
-- statement:
--   The Germ construction uses the jets vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HighestWeightGapBound.lean#L244-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HighestWeightGapBound.lean#L244-L284

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Definitions.hex_f9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JetUniquenessAlgebraicStatement
import Definitions.hex_fc.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightGapBound
import Theorems.hex_60.hex_68.Thm_Formalism_REAL_compact_span_stable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Germ
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}

theorem GlobalTheory.Jet.Germ.jets_vanish {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ V} {lam : Fin n → ℝ} {g : ℝ} {u : V}
    (h1 : GlRel E) (h2 : IsUnitary ε E) (h3 : KHighest ε E (LamOf ε lam) u)
    (h4 : FiniteDimensional ℂ (kSpan ε E u)) (h5 : ∀ a b : Fin n, a < b → ε a ≠ ε b → g ≤ lam a - lam b)
    (h6 : 2 * (n : ℝ) < g) (J : kSpan ε E u →ₗ[ℂ] (List (Fin n × Fin n) → V)) (hmem : ∀ x, J x ∈ jets ε E u)
    (hr : ∀ c d (h : ε c = ε d) (x : kSpan ε E u) w,
      J ⟨E c d x, compact_span_stable u c d h x x.2⟩ w = J x (w ++ [(c, d)]))
    (hm : ∀ G (hG : G ∈ Vminus ε E (LamOf ε lam) u) w,
      ∑ a, ∑ b, J ⟨at1 G a b, vminus_mem hG a b⟩ (w ++ [(a, b)]) = 0)
    (h0 : ∀ x, J x [] = 0) : ∀ x w, J x w = 0 := by sorry
