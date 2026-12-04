-- Prove2me | Theorems.hex_39.hex_4c.Thm_Formalism_IndefR_Eqv_KerDiag_bumpQ_nonneg
-- name    : Formalism.IndefR.Eqv.KerDiag.bumpQ_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:22:24.209217+00:00
-- url     : https://prove2.me/theorems/394c33c2-f1de-5b37-9ed4-bd8c9820c722
-- title:
--   Ker Diag: bump Q nonneg
-- statement:
--   The Ker Diag construction uses the bump Q nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ApproxId.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ApproxId.lean#L49-L49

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

theorem Formalism.IndefR.Eqv.KerDiag.bumpQ_nonneg (r : ℝ) (m : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ bumpQ r m := by sorry
