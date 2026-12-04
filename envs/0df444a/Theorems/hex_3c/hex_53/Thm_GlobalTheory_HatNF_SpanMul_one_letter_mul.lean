-- Prove2me | Theorems.hex_3c.hex_53.Thm_GlobalTheory_HatNF_SpanMul_one_letter_mul
-- name    : GlobalTheory.HatNF.SpanMul.one_letter_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:14:06.679616+00:00
-- url     : https://prove2.me/theorems/3c53e435-8e17-5667-b414-4fd45073c555
-- title:
--   Span Mul: one letter mul
-- statement:
--   The Span Mul construction uses the one letter mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormalFormProductSpanLeftMulClosed.lean#L70-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormalFormProductSpanLeftMulClosed.lean#L70-L79

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_4e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLetterMulBoundedFactorMemNormalFormSpanStatement
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactorsStatement
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormProductSpanLeftMulClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.SpanMul
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem GlobalTheory.HatNF.SpanMul.one_letter_mul (d : Q.NFData P A) (hD : ∀ b ∈ bmon d, Commute b d.L.Di)
    (hG : ∀ b ∈ bmon d, Commute b (TL.gI d.L)) (hDG : Commute d.L.Di (TL.gI d.L)) (T T' : Set A)
    (i₀ j₀ n i j : ℕ) (u : A) (hu : ∀ X ∈ T', X * u ∈ nfSpan d T i₀ j₀ n) :
    ∀ x ∈ nfSpan d T' i j 1, x * u ∈ nfSpan d T (i₀ + i) (j₀ + j) n := by sorry
