-- Prove2me | Theorems.hex_0c.hex_84.Thm_Formalism_IndefR_Eqv_KerDiag_entry_sq_le_qdist
-- name    : Formalism.IndefR.Eqv.KerDiag.entry_sq_le_qdist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:56:57.125086+00:00
-- url     : https://prove2.me/theorems/0c846e3f-7f2f-5a92-a54c-8948a33a2fe5
-- title:
--   Ker Diag: entry sq le qdist
-- statement:
--   The Ker Diag construction uses the entry sq le qdist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ApproxId.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ApproxId.lean#L27-L40

import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Metric Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem Formalism.IndefR.Eqv.KerDiag.entry_sq_le_qdist (m : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖m i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 ≤ qdist m := by sorry
