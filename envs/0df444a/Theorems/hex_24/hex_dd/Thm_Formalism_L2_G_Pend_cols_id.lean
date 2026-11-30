-- Prove2me | Theorems.hex_24.hex_dd.Thm_Formalism_L2_G_Pend_cols_id
-- name    : Formalism.L2.G.Pend.cols_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:16:51.445046+00:00
-- url     : https://prove2.me/theorems/24ddb874-f6d6-5e6c-a057-ddc6eba66a2e
-- title:
--   Pend: cols id
-- statement:
--   The Pend construction uses the cols id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L102-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L102-L112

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

theorem Formalism.L2.G.Pend.cols_id {N N' : ℕ} (hN : N ≤ N') (y : Matrix (Fin N') (Fin N') R) (d : Matrix (Fin N) (Fin N') R)
    (sh : Fin N → Fin N') (hsh : ∀ t, (sh t).val = N' - N + t.val) (x : Fin N → ℕ → R) (c : ℕ) (h : Fin c → ℕ)
    (hh : ∀ k, h k ≤ N) :
    (y.adjugate.submatrix sh id * d.transpose).det ^ c * y.det ^ (∑ k, (N' - h k)) *
        ∏ k, (catM (h k) (y.adjugate.submatrix sh id * d.transpose).adjugate x).det =
      (y.adjugate.submatrix sh id * d.transpose).det ^ (∑ k, (N - h k)) * y.det ^ (c * (N' - 1)) *
        ∏ k, (catM (h k) y (mulC d.transpose x)).det := by sorry
