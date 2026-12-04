-- Prove2me | Theorems.hex_19.hex_0b.Thm_GlobalTheory_Pst_eq_of_pow_eq_one_of_norm_sub_lt
-- name    : GlobalTheory.Pst.eq_of_pow_eq_one_of_norm_sub_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:47:32.377039+00:00
-- url     : https://prove2.me/theorems/190b2f86-9f68-562a-9400-6172813d012d
-- title:
--   Pst: eq of pow eq one of norm sub lt
-- statement:
--   The Pst construction uses the eq of pow eq one of norm sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqOfPowEqOneOfNormSubLt.lean#L14-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqOfPowEqOneOfNormSubLt.lean#L14-L59

import Mathlib
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Pst.eq_of_pow_eq_one_of_norm_sub_lt {x y : Om l} {m : ℕ} (hm : ¬ l ∣ m) (hx : x ^ m = 1)
    (hy : y ^ m = 1) (h : ‖x - y‖ < 1) : x = y := by sorry
