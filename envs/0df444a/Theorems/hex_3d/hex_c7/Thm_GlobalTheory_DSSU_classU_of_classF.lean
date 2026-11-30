-- Prove2me | Theorems.hex_3d.hex_c7.Thm_GlobalTheory_DSSU_classU_of_classF
-- name    : GlobalTheory.DSSU.classU_of_classF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:39.745452+00:00
-- url     : https://prove2.me/theorems/3dc7f44b-06c0-5901-b644-3a4aedf10a67
-- title:
--   DSSU: class U of class F
-- statement:
--   The DSSU construction uses the class U of class F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassificationUnitaryOfFull.lean#L12-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassificationUnitaryOfFull.lean#L12-L69

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_8f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraPermuteStatement
import Definitions.hex_c4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignKeyTrueLtFalse
import Definitions.hex_7c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqIntIrrPerm
import Definitions.hex_63.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupStructuresPermConjInvariant
import Definitions.hex_45.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationUnitaryOfFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.DSSU

theorem GlobalTheory.DSSU.classU_of_classF : ∀ n : ℕ, (∀ ε : Fin n → Bool, ClassF ε) → ClassU n := by sorry
