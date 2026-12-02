-- Prove2me | Theorems.hex_0c.hex_47.Thm_Formalism_L2_G_Pend_pderiv_linP
-- name    : Formalism.L2.G.Pend.pderiv_linP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:35:37.077784+00:00
-- url     : https://prove2.me/theorems/0c470ce1-8170-57e0-bf4e-36de4bb9dfdc
-- title:
--   Pend: pderiv lin P
-- statement:
--   The Pend construction uses the pderiv lin P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L92-L101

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
open MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
variable (L : σ → σ → S)

theorem Formalism.L2.G.Pend.pderiv_linP (x y : σ) : pderiv y (linP L x) = C (L x y) := by sorry
