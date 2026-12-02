-- Prove2me | Theorems.hex_36.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_lpMinor_rename
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.lpMinor_rename
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:54:05.554096+00:00
-- url     : https://prove2.me/theorems/36484a43-f5f3-5869-adf2-9517b673604b
-- title:
--   Trace Integrality: lp Minor rename
-- statement:
--   The Trace Integrality construction uses the lp Minor rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColAddGenCastSuccRename.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColAddGenCastSuccRename.lean#L42-L52

import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.lpMinor_rename (R : Type) [CommRing R] {n : ℕ} (s : ℕ) (hr : s ≤ n + 1) (hn : s ≤ n) :
    lpMinor R (r := n + 1) (n := n + 1) s hr (by omega) =
      rename (colEmb (n + 1) n) (lpMinor R (r := n + 1) (n := n) s hr hn) := by sorry
