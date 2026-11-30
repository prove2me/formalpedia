-- Prove2me | Theorems.hex_2f.hex_fc.Thm_GlobalTheory_IsoTriv_inv_int
-- name    : GlobalTheory.IsoTriv.inv_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:25:48.776857+00:00
-- url     : https://prove2.me/theorems/2ffcfada-7169-57a7-be95-58c7888a9662
-- title:
--   Iso Triv: inv int
-- statement:
--   The Iso Triv construction uses the inv int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIntegralUnitsSubgroupExpHomProof.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIntegralUnitsSubgroupExpHomProof.lean#L50-L61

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
omit [CharZero C]

theorem GlobalTheory.IsoTriv.inv_int (v : AddValuation C (WithTop ℝ)) (U : MvPowerSeries σ C) (hU : MvIsInt v U)
    (h1 : constantCoeff U = 1) : ∃ U', MvIsInt v U' ∧ U * U' = 1 := by sorry
