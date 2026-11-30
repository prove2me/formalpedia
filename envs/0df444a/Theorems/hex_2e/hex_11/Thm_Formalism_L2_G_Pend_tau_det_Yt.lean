-- Prove2me | Theorems.hex_2e.hex_11.Thm_Formalism_L2_G_Pend_tau_det_Yt
-- name    : Formalism.L2.G.Pend.tau_det_Yt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:48:49.824153+00:00
-- url     : https://prove2.me/theorems/2e11c94d-82bb-5c72-93b5-a366ac7bd4ae
-- title:
--   Pend: tau det Yt
-- statement:
--   The Pend construction uses the tau det Yt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L564-L569
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L564-L569

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))

theorem Formalism.L2.G.Pend.tau_det_Yt (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    lamB X Kc j (fun v => (B v)⁻¹) (YtMat X Kc j v s).det = cD X Kc j (ec X Kc j B v s) * (YtMat X Kc j v s).det := by sorry
