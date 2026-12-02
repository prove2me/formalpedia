-- Prove2me | Theorems.hex_39.hex_d5.Thm_Formalism_L2_G_Pend_hasSubst_linS
-- name    : Formalism.L2.G.Pend.hasSubst_linS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:35:37.062513+00:00
-- url     : https://prove2.me/theorems/39d5bb45-0296-505b-aad0-986b0a1727b1
-- title:
--   Pend: has Subst lin S
-- statement:
--   The Pend construction uses the has Subst lin S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L182-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L182-L186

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
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] {K : Type} [Field K] [Algebra K S]
variable (Lk : σ → σ → K)

theorem Formalism.L2.G.Pend.hasSubst_linS : MvPowerSeries.HasSubst (linS Lk) := by sorry
