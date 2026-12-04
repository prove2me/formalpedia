-- Prove2me | Theorems.hex_1a.hex_01.Thm_GlobalTheory_GoodLat_Road_fullLat_of_kappa
-- name    : GlobalTheory.GoodLat.Road.fullLat_of_kappa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:07:10.322959+00:00
-- url     : https://prove2.me/theorems/1a010267-29ee-55f6-ad7b-90c52a801613
-- title:
--   Road: full Lat of kappa
-- statement:
--   The Road construction uses the full Lat of kappa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MLatAnyLevelOfFullLattice.lean#L132-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MLatAnyLevelOfFullLattice.lean#L132-L140

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Theorems.hex_e5.hex_a9.Thm_Formalism_L2_Pj_isVal_valSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice

theorem GlobalTheory.GoodLat.Road.fullLat_of_kappa (H : IntegralCuspFormsFullLattice) {D : D7} (T : Core D) (hT : LawsM T) {j : ℕ} (hj : InR D j)
    {w : WeightFamilies.Wt D j} (hw : IsKappa D j w) :
    FullLat (T.cuspA j (wtA w) w.n) (valSet (T.Q.Xo j) T.Q.c (algCls (T.Q.Xo j) T.Q.c)) fun la => isVal_valSet la := by sorry
