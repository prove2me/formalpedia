-- Prove2me | Theorems.hex_40.hex_23.Thm_GlobalTheory_HatNF_hats_mem_nfSpan
-- name    : GlobalTheory.HatNF.hats_mem_nfSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:16:49.020592+00:00
-- url     : https://prove2.me/theorems/40231ceb-0d9e-5971-aaf9-3b1fab0f05b9
-- title:
--   Hat NF: hats mem nf Span
-- statement:
--   The Hat NF construction uses the hats mem nf Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLettersMemNormalFormProductSpan.lean#L40-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLettersMemNormalFormProductSpan.lean#L40-L73

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_20.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_R0MemNfSpanOfHatHypStatement
import Definitions.hex_5a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormProductSpanLeftMulClosedStatement
import Definitions.hex_b4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MinusHatsTaylorCoeffLeibnizRuleStatement
import Definitions.hex_29.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlusHatsTaylorCoeffLeibnizRuleStatement
import Definitions.hex_6a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_VecPolyMemSpanValuesStatement
import Definitions.hex_d9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersMemNormalFormProductSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF

theorem GlobalTheory.HatNF.hats_mem_nfSpan : ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (d : Q.NFData P A), HatHyp d → ∀ (T : Set A) (a : ℕ), (∀ x ∈ basics d, x ∈ nfSpan d T 0 a 1) → ∀ X ∈ hats d.L, X ∈ nfSpan d T 0 a 1 := by sorry
