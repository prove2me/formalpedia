-- Prove2me | Theorems.hex_2e.hex_8e.Thm_ReciprocityTheory_Cheb_splitC_indicator_le
-- name    : ReciprocityTheory.Cheb.splitC_indicator_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T10:49:24.129728+00:00
-- url     : https://prove2.me/theorems/2e8e01a8-3aab-4d64-89f6-e622f9de9dfd
-- title:
--   Cheb: split C indicator le
-- statement:
--   The Cheb construction uses the split C indicator le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/SplitC.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/SplitC.lean#L21-L34

import Definitions.hex_e7.hex_44.Def_ReciprocityTheory_Chebotarev_SplitDef
import Definitions.hex_04.hex_ac.Def_ReciprocityTheory_Chebotarev_SplitF
import Definitions.hex_b8.hex_e9.Def_ReciprocityTheory_Chebotarev_ChebyshevLambdaSubPsiBounded
import Definitions.hex_84.hex_62.Def_ReciprocityTheory_Chebotarev_SplitC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
open ReciprocityTheory ReciprocityTheory.Cheb

theorem ReciprocityTheory.Cheb.splitC_indicator_le {E : Type} [Field E] [NumberField E] (S : Set (Prm E)) (hS : S.Finite) (s : ℝ)
    (hs : 0 ≤ s) : ∑' q, S.indicator (fun q : Prm E => ((Nrm q : ℕ) : ℝ) ^ (-s)) q ≤ hS.toFinset.card := by sorry
