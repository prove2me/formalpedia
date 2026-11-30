-- Prove2me | Theorems.hex_24.hex_3b.Thm_Formalism_L2_G_Pend_ap_sum_left
-- name    : Formalism.L2.G.Pend.ap_sum_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:17:04.239687+00:00
-- url     : https://prove2.me/theorems/243b6c8e-d7a9-59da-bae9-43cdc015c8bf
-- title:
--   Pend: ap sum left
-- statement:
--   The Pend construction uses the ap sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L52-L53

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

theorem Formalism.L2.G.Pend.ap_sum_left {ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ S) (F : MvPolynomial σ S) :
    ap (∑ i ∈ s, P i) F = ∑ i ∈ s, ap (P i) F := by sorry
