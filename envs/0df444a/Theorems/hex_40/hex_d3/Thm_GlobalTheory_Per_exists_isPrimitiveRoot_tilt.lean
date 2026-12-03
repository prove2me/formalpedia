-- Prove2me | Theorems.hex_40.hex_d3.Thm_GlobalTheory_Per_exists_isPrimitiveRoot_tilt
-- name    : GlobalTheory.Per.exists_isPrimitiveRoot_tilt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:53:17.035511+00:00
-- url     : https://prove2.me/theorems/40d3fdd1-acf2-5892-9a0f-afe090aec262
-- title:
--   Per: exists is Primitive Root tilt
-- statement:
--   The Per construction uses the exists is Primitive Root tilt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyClosureHomTiltField.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyClosureHomTiltField.lean#L20-L32

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_be.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTiltRootOfUnity
import Definitions.hex_0f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisAlt
import Definitions.hex_2b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyClosureHomTiltField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Per

theorem GlobalTheory.Per.exists_isPrimitiveRoot_tilt (l : ℕ) [hl : Fact l.Prime] (m : ℕ) (hm : 0 < m) (hlm : ¬ l ∣ m) :
    ∃ e : Per.Fl l, IsPrimitiveRoot e m := by sorry
