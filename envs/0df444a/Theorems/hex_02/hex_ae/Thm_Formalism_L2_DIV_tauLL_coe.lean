-- Prove2me | Theorems.hex_02.hex_ae.Thm_Formalism_L2_DIV_tauLL_coe
-- name    : Formalism.L2.DIV.tauLL_coe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:21:01.826654+00:00
-- url     : https://prove2.me/theorems/02ae4f8e-3362-559a-b540-9b975448810e
-- title:
--   DIV: tau LL coe
-- statement:
--   The DIV construction uses the tau LL coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ConjugationAtDistinguishedPlace.lean#L102-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ConjugationAtDistinguishedPlace.lean#L102-L113

import Mathlib
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_98.hex_56.Def_Formalism_LocalToGlobal_UnitaryNorms_IotaABijective
import Definitions.hex_23.hex_3c.Def_Formalism_QuotientMetricDivisors_RatHermLcvTwist
import Definitions.hex_fa.hex_ad.Def_Formalism_LocalToGlobal_Divisibility_ConjugationAtDistinguishedPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.L2.Host Formalism.DivisionValues

theorem Formalism.L2.DIV.tauLL_coe {L LL : Fld} [Normal ℚ LL] (h : L ≤ LL) (s : L →ₐ[ℚ] Qb) (x : L) :
    ((tauLL h s x : LL) : Qb) = s x := by sorry
