-- Prove2me | Theorems.hex_45.hex_d8.Thm_Formalism_L2_G_Pend_subst_actS
-- name    : Formalism.L2.G.Pend.subst_actS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:57:37.198092+00:00
-- url     : https://prove2.me/theorems/45d8409c-2721-5fad-832f-cfe62c4ae0f1
-- title:
--   Pend: subst act S
-- statement:
--   The Pend construction uses the subst act S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L282-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L282-L297

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.G.Pend.subst_actS (j : ℕ) (B B' : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) (z : X.ZA j) :
    MvPowerSeries.subst (actS X Kc j B) (actS X Kc j B' z) = actS X Kc j (fun v => B v * B' v) z := by sorry
