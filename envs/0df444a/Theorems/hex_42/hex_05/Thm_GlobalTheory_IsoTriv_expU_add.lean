-- Prove2me | Theorems.hex_42.hex_05.Thm_GlobalTheory_IsoTriv_expU_add
-- name    : GlobalTheory.IsoTriv.expU_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:25:44.942964+00:00
-- url     : https://prove2.me/theorems/420587f9-b774-55f4-b574-969275a264b1
-- title:
--   Iso Triv: exp U add
-- statement:
--   The Iso Triv construction uses the exp U add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIntegralUnitsSubgroupExpHomProof.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIntegralUnitsSubgroupExpHomProof.lean#L18-L32

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_8a.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtCoeffSingleSubst
import Definitions.hex_e3.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIntegralUnitsSubgroupExpHomProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv
open MvPowerSeries ReciprocityTheory.PGsh
variable {C : Type} [Field C] [CharZero C] {σ : Type}

theorem GlobalTheory.IsoTriv.expU_add (s t : MvPowerSeries σ C) (hs : constantCoeff s = 0) (ht : constantCoeff t = 0) :
    PowerSeries.subst (s + t) (PowerSeries.exp C) =
      PowerSeries.subst s (PowerSeries.exp C) * PowerSeries.subst t (PowerSeries.exp C) := by sorry
