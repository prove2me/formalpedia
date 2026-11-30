-- Prove2me | Theorems.hex_27.hex_1c.Thm_GlobalTheory_UnitriTuple_colOp_pow
-- name    : GlobalTheory.UnitriTuple.colOp_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:17:04.451016+00:00
-- url     : https://prove2.me/theorems/271ca94b-bc64-5ef5-911b-4af643bf72b4
-- title:
--   Unitri Tuple: col Op pow
-- statement:
--   The Unitri Tuple construction uses the col Op pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularColumnOpsPreserveHaarTuplesHermitia.lean#L113-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularColumnOpsPreserveHaarTuplesHermitia.lean#L113-L123

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_95.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilpotentOfStrict
import Definitions.hex_12.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularColumnOpsPreserveHaarTuplesHermitia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.UnitriTuple

theorem GlobalTheory.UnitriTuple.colOp_pow {R : Type*} [CommRing R] {a n : ℕ} (w : Matrix (Fin a) (Fin a) R) (j : ℕ)
    (X : Fin a → Fin n → R) (b : Fin a) :
    ((colOp (n := n) w ^ j) X) b = ∑ c, (w ^ j) c b • X c := by sorry
