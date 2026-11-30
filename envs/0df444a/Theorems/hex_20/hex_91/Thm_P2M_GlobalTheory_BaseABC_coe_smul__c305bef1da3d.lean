-- Prove2me | Theorems.hex_20.hex_91.Thm_P2M_GlobalTheory_BaseABC_coe_smul__c305bef1da3d
-- name    : P2M_GlobalTheory_BaseABC_coe_smul__c305bef1da3d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:18.439135+00:00
-- url     : https://prove2.me/theorems/2091cae5-7a9a-5bc2-a04a-bc204e901972
-- title:
--   P2 M Global Theory Base ABC coe smul  c305bef1da3d: P2 M Global Theory Base ABC coe smul  c305bef1da3d
-- statement:
--   The P2 M Global Theory Base ABC coe smul  c305bef1da3d construction uses the P2 M Global Theory Base ABC coe smul  c305bef1da3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiGammaReductionBaseLatticeBounds.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiGammaReductionBaseLatticeBounds.lean#L54-L55

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_1d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLatticeStatement
import Definitions.hex_60.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaReductionBaseLatticeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseABC
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]

theorem P2M_GlobalTheory_BaseABC_coe_smul__c305bef1da3d {m : ℕ} (c : k⟦X⟧) (y : Vc k m) : c • y = (c : k⸨X⸩) • y := by sorry

alias «GlobalTheory».«BaseABC».«coe_smul'» := P2M_GlobalTheory_BaseABC_coe_smul__c305bef1da3d
