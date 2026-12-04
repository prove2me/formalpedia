-- Prove2me | solution 1 for GlobalTheory.T.word_m_decomposition_self_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:06:34.892554+00:00
-- url     : https://prove2.me/submissions/c4b76c4f-6fdd-436e-9b51-851f3ae9e809

import Mathlib
import Definitions.hex_12.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordMDecompositionSelfAdjoint
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_b3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordMDecompositionSelfAdjointStatement
import Theorems.hex_3e.hex_65.Thm_GlobalTheory_HatNF_MShapeNF_mshape


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (d : Q.NFData P A), HatHyp d → ∀ (L : LevelData A P.r) (st : Start A) (s : ℂ), Comparison₂ d L st s → ∀ (S : Type) [Fintype S] [DecidableEq S], ∀ w : List (Letter ℂ S), admitted st w → ∀ Y ∈ (ofWord L st w).inv, star Y = Y → Y - 1 ∈ (ofWord L st w).inv → ∃ E : SlopeTestRemainingChoices S A, (∀ e e', E e e' ∈ nfSpan d ∅ 0 0 0) ∧ (ofWord L st w).m L Y = io (d.L.m0 Y) + io (d.L.ζ * d.L.ζbi * d.L.GGi) * E := by
  first | exact @GlobalTheory.HatNF.MShapeNF.mshape | exact GlobalTheory.HatNF.MShapeNF.mshape | (intros; apply GlobalTheory.HatNF.MShapeNF.mshape <;> assumption)
end _root_.GlobalTheory.T
