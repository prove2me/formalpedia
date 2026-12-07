-- Prove2me | Theorems.hex_32.hex_44.Thm_GlobalTheory_KummerMove_exists_move
-- name    : GlobalTheory.KummerMove.exists_move
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:57.042356+00:00
-- url     : https://prove2.me/theorems/3244d7fe-2faf-577b-9636-67386cdb41e7
-- title:
--   Kummer Move: exists move
-- statement:
--   The Kummer Move construction uses the exists move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisElementMovingTiltedUniformizer.lean#L240-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisElementMovingTiltedUniformizer.lean#L240-L259

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_60.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowRamifiedUniformizerFieldZpow
import Definitions.hex_8c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElementMovingTiltedUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.KummerMove
variable {l : ℕ} [hl : Fact l.Prime]
variable {e : ℕ} [NeZero e]

theorem GlobalTheory.KummerMove.exists_move (a : ℕ) [NeZero a] (ϖ : PiSys l e) :
    ∃ g : GQ l, g ∈ GK (ϖ.field a) ∧ (∀ (n : ℕ) (y : Om l), y ^ l ^ n = 1 → g y = y) ∧
      ∃ n, g (ϖ.seq n) ≠ ϖ.seq n := by sorry
