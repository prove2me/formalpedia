-- Prove2me | Theorems.hex_0d.hex_f8.Thm_GlobalTheory_CompanionTheory_QSplitPf_integral_mul_rr
-- name    : GlobalTheory.CompanionTheory.QSplitPf.integral_mul_rr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:37:26.846694+00:00
-- url     : https://prove2.me/theorems/0df88b30-83c3-5005-a6bc-9565221a7d85
-- title:
--   QSplit Pf: integral mul rr
-- statement:
--   The QSplit Pf construction uses the integral mul rr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L246-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L246-L305

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfRightInv
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QSplitPf
variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]

theorem GlobalTheory.CompanionTheory.QSplitPf.integral_mul_rr (β : Measure B) [β.IsHaarMeasure] (Γ' K U : Subgroup B) (hKo : IsOpen (K : Set B))
    (hKc : IsCompact (K : Set B)) (hU : IsOpen (U : Set B)) (F : B → ℂ) (hF : ∀ u ∈ U, ∀ y, F (y * u) = F y)
    (hS : {q : DoubleCoset.Quotient (Γ' : Set B) (K : Set B) | ∃ k ∈ K, F (Quotient.out q * k) ≠ 0}.Finite) :
    ∫ y, F y * (((rr Γ' K y).toReal : ℝ) : ℂ) ∂β = (β.real K : ℂ) * dcSum Γ' K F := by sorry
