-- Prove2me | Theorems.hex_02.hex_a9.Thm_P2M_GlobalTheory_WH_PullCoc__Multi_append_ed42dd90ab83
-- name    : P2M_GlobalTheory_WH_PullCoc__Multi_append_ed42dd90ab83
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:50:07.995898+00:00
-- url     : https://prove2.me/theorems/02a9605c-cd61-51a5-ab7e-20c915364d42
-- title:
--   P2 M Global Theory WH Pull Coc  Multi append ed42dd90ab83: P2 M Global Theory WH Pull Coc  Multi append ed42dd90ab83
-- statement:
--   The P2 M Global Theory WH Pull Coc  Multi append ed42dd90ab83 construction uses the P2 M Global Theory WH Pull Coc  Multi append ed42dd90ab83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L148-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L148-L155

import Mathlib
import Definitions.hex_1d.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCanFam
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler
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
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct
open GlobalTheory GlobalTheory.WH GlobalTheory.WH.PullCoc

theorem P2M_GlobalTheory_WH_PullCoc__Multi_append_ed42dd90ab83 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (p q : ℕ) (u : Fin p → M) (u' : Fin q → M) :
    ExteriorAlgebra.ιMulti R (p + q) (Fin.append u u') = ExteriorAlgebra.ιMulti R p u * ExteriorAlgebra.ιMulti R q u' := by sorry

alias «GlobalTheory».«WH».«PullCoc».«ιMulti_append» := P2M_GlobalTheory_WH_PullCoc__Multi_append_ed42dd90ab83
