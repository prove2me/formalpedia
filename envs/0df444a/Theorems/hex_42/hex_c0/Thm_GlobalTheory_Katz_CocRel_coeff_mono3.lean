-- Prove2me | Theorems.hex_42.hex_c0.Thm_GlobalTheory_Katz_CocRel_coeff_mono3
-- name    : GlobalTheory.Katz.CocRel.coeff_mono3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:25:37.719698+00:00
-- url     : https://prove2.me/theorems/42c0a7c1-7107-517e-8031-318ac92791ef
-- title:
--   Coc Rel: coeff mono3
-- statement:
--   The Coc Rel construction uses the coeff mono3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveTwoCocycleCoeffRelationsOnePair.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveTwoCocycleCoeffRelationsOnePair.lean#L29-L37

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_54.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalTwoGroupsRules
import Definitions.hex_4c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveTwoCocycleCoeffRelationsOnePair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.CocRel
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}

theorem GlobalTheory.Katz.CocRel.coeff_mono3 (a b c i j l : ℕ) (r : ℕ) :
    coeff (R := R) (ex3 i j l) (X 0 ^ a * X 1 ^ b * X 2 ^ c * (r : MvPowerSeries (Fin 3) R)) =
      if a = i ∧ b = j ∧ c = l then (r : R) else 0 := by sorry
