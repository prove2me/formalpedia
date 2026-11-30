-- Prove2me | Theorems.hex_2a.hex_c8.Thm_Formalism_G0_TailConcavityP_fTail_eq
-- name    : Formalism.G0.TailConcavityP.fTail_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:10:31.17983+00:00
-- url     : https://prove2.me/theorems/2ac83e94-3533-4d8c-89b5-a85febeac000
-- title:
--   Tail Concavity P: f Tail eq
-- statement:
--   The Tail Concavity P construction uses the f Tail eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/TailConcavity.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/TailConcavity.lean#L32-L40

import Definitions.hex_f6.hex_6a.Def_Formalism_SubspaceCounting_StatementB
import Definitions.hex_eb.hex_57.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TailConcavity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.G0
open Formalism.G0.TailConcavityP

theorem Formalism.G0.TailConcavityP.fTail_eq (k y : ℕ) :
    fTail k y = ∑ i ∈ range k, (Real.log ((y : ℝ) + i + 1) - Real.log ((i : ℝ) + 1)) := by sorry
