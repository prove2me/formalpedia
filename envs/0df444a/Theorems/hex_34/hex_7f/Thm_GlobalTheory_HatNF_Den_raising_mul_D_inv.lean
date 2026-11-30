-- Prove2me | Theorems.hex_34.hex_7f.Thm_GlobalTheory_HatNF_Den_raising_mul_D_inv
-- name    : GlobalTheory.HatNF.Den.raising_mul_D_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:59:52.392164+00:00
-- url     : https://prove2.me/theorems/347fbfcd-6056-53d3-bb8d-4e976f3bd884
-- title:
--   Den: raising mul D inv
-- statement:
--   The Den construction uses the raising mul D inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLettersPassDiGIBoundedFactors.lean#L81-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLettersPassDiGIBoundedFactors.lean#L81-L90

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
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)

theorem GlobalTheory.HatNF.Den.raising_mul_D_inv (Y : ℂ) : L.R0 Y * L.Di =
    L.Di * L.R0 (Y - 1) - L.TT • (L.Db * L.Di * L.ζbi * L.Di * L.Ahat (Y - 1)) := by sorry
