-- Prove2me | Theorems.hex_3b.hex_ce.Thm_Formalism_L2_G_Pend_kapStab_of_trivStab
-- name    : Formalism.L2.G.Pend.kapStab_of_trivStab
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:19.916816+00:00
-- url     : https://prove2.me/theorems/3bce7425-2bd5-53ee-9de7-3ebbd23d987f
-- title:
--   Pend: kap Stab of triv Stab
-- statement:
--   The Pend construction uses the kap Stab of triv Stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L173-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/InvarianceRepresentativesTrivial.lean#L173-L175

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
variable (hp0 : (p : Kc) ≠ 0)
include hp0
omit hp0
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
include hp0

theorem Formalism.L2.G.Pend.kapStab_of_trivStab (h : ∀ j c, (X.Lv.lev j c).TrivStab) : KapStab X Kc := by sorry
