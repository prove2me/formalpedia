-- Prove2me | Theorems.hex_0b.hex_23.Thm_GlobalTheory_HatNF_Den_Di_mul_hatLetter_mem_normalFormSpan
-- name    : GlobalTheory.HatNF.Den.Di_mul_hatLetter_mem_normalFormSpan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:56:45.85355+00:00
-- url     : https://prove2.me/theorems/0b23a5fa-017a-50b1-b52a-4535ece1e26d
-- title:
--   Den: Di mul hat Letter mem normal Form Span
-- statement:
--   The Den construction uses the Di mul hat Letter mem normal Form Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLettersPassDiGIBoundedFactors.lean#L248-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLettersPassDiGIBoundedFactors.lean#L248-L250

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
variable {P : M.Par} (d : Q.NFData P A)

theorem GlobalTheory.HatNF.Den.Di_mul_hatLetter_mem_normalFormSpan {X : A} (hX : X ∈ hats d.L) : d.L.Di * X ∈ nfSpan d (hats d.L) 1 0 1 := by sorry
