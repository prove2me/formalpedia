-- Prove2me | solution 2 for GlobalTheory.T.normalFormProductSpan_left_mul_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:44:15.83731+00:00
-- url     : https://prove2.me/submissions/17ca2583-531a-4969-8ab0-28d1840bb130

import Mathlib
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormProductSpanLeftMulClosed
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_5a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormProductSpanLeftMulClosedStatement
import Theorems.hex_66.hex_ad.Thm_Formalism_FourierDecayAlt_P_MAx3_H_span_mul
import Theorems.hex_c2.hex_d0.Thm_GlobalTheory_HatNF_SpanMul_span_mul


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
theorem _root_.solution : ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (d : Q.NFData P A), HatHyp d → ∀ T : Set A, (∀ i j n, ∀ x ∈ nfSpan d T i j n, (∀ b ∈ bmon d, b * x ∈ nfSpan d T i j n) ∧ d.L.Di * x ∈ nfSpan d T (i + 1) j n ∧ TL.gI d.L * x ∈ nfSpan d T i (j + 1) n) ∧ ∀ a : ℕ, (∀ X ∈ hats d.L, X ∈ nfSpan d T 0 a 1) → ∀ i j n, ∀ X ∈ hats d.L, ∀ x ∈ nfSpan d T i j n, X * x ∈ nfSpan d T i (j + a) (n + 1) := by
  first | exact @GlobalTheory.HatNF.SpanMul.span_mul | exact GlobalTheory.HatNF.SpanMul.span_mul | (intros; apply GlobalTheory.HatNF.SpanMul.span_mul <;> assumption)
end _root_.GlobalTheory.T
