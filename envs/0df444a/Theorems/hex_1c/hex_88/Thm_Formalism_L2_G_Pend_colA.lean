-- Prove2me | Theorems.hex_1c.hex_88.Thm_Formalism_L2_G_Pend_colA
-- name    : Formalism.L2.G.Pend.colA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:05:43.14221+00:00
-- url     : https://prove2.me/theorems/1c88ec9b-deef-5c84-ab63-9e34ec763c22
-- title:
--   Pend: col A
-- statement:
--   The Pend construction uses the col A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L63-L65

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {R : Type*} [CommRing R]

theorem Formalism.L2.G.Pend.colA {n : ℕ} (l : ℕ) (hl : l ≤ n) (M : Matrix (Fin n) (Fin n) R) (x : Fin n → ℕ → R) :
    M.det * (catM l M.adjugate x).det = M.det ^ (n - l) * lastMinor l hl (mulC M x) := by sorry
