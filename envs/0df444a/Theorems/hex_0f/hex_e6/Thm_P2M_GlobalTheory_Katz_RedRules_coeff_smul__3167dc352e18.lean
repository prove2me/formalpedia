-- Prove2me | Theorems.hex_0f.hex_e6.Thm_P2M_GlobalTheory_Katz_RedRules_coeff_smul__3167dc352e18
-- name    : P2M_GlobalTheory_Katz_RedRules_coeff_smul__3167dc352e18
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:08:47.184939+00:00
-- url     : https://prove2.me/theorems/0fe6f526-31a9-5ad8-aa8a-6da855993f6d
-- title:
--   P2 M Global Theory Katz Red Rules coeff smul  3167dc352e18: P2 M Global Theory Katz Red Rules coeff smul  3167dc352e18
-- statement:
--   The P2 M Global Theory Katz Red Rules coeff smul  3167dc352e18 construction uses the P2 M Global Theory Katz Red Rules coeff smul  3167dc352e18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesReductionModPrimeRules.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesReductionModPrimeRules.lean#L13-L16

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_2f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesReductionModPrimeRules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.RedRules
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (σ : Type)

theorem P2M_GlobalTheory_Katz_RedRules_coeff_smul__3167dc352e18 (r : WittVector p k) (f : MvPowerSeries σ (Fr p k)) (α : σ →₀ ℕ) :
    coeff α (r • f) = algebraMap _ (Fr p k) r * coeff α f := by sorry

alias «GlobalTheory».«Katz».«RedRules».«coeff_smul'» := P2M_GlobalTheory_Katz_RedRules_coeff_smul__3167dc352e18
