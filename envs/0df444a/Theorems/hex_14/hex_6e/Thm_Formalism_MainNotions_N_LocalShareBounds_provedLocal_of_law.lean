-- Prove2me | Theorems.hex_14.hex_6e.Thm_Formalism_MainNotions_N_LocalShareBounds_provedLocal_of_law
-- name    : Formalism.MainNotions.N.LocalShareBounds.provedLocal_of_law
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:32:24.691598+00:00
-- url     : https://prove2.me/theorems/146e644a-b605-5d8e-a387-48014b8d9c6e
-- title:
--   Local Share Bounds: proved Local of law
-- statement:
--   The Local Share Bounds construction uses the proved Local of law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalShareBounds.lean#L221-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalShareBounds.lean#L221-L271

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable {D : D7}

theorem Formalism.MainNotions.N.LocalShareBounds.provedLocal_of_law (hW : PropW D) {eV : VecAt D} {CL : ℝ} (hCL : 0 ≤ CL) (hL : lawL D eV CL)
    (hA : TieAdmG D) (hr : ∀ k, (D.R.r : ℝ) ^ 2 ≤ 1 / ((CL + 1) * 2 ^ 12) * D.host.g k) :
    LocalShareBound D eV (10 ^ 10) (1 / 5) 0 := by sorry
