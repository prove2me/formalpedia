-- Prove2me | Theorems.hex_0e.hex_cf.Thm_GlobalTheory_Per_nonempty_algClosure_zmod_to_tilt
-- name    : GlobalTheory.Per.nonempty_algClosure_zmod_to_tilt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:53:12.748097+00:00
-- url     : https://prove2.me/theorems/0ecf5d75-62ff-5f4c-82ab-874fbc516273
-- title:
--   Per: nonempty alg Closure zmod to tilt
-- statement:
--   The Per construction uses the nonempty alg Closure zmod to tilt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyClosureHomTiltField.lean#L34-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyClosureHomTiltField.lean#L34-L59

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

theorem GlobalTheory.Per.nonempty_algClosure_zmod_to_tilt :
    ∀ (l : ℕ) [Fact l.Prime], Nonempty (AlgebraicClosure (ZMod l) →+* Per.Fl l) := by sorry
