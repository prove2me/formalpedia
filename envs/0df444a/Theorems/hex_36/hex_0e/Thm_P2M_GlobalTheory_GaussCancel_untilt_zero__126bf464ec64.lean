-- Prove2me | Theorems.hex_36.hex_0e.Thm_P2M_GlobalTheory_GaussCancel_untilt_zero__126bf464ec64
-- name    : P2M_GlobalTheory_GaussCancel_untilt_zero__126bf464ec64
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:44.445801+00:00
-- url     : https://prove2.me/theorems/360e56f8-59b7-59d7-984a-fa59de755669
-- title:
--   P2 M Global Theory Gauss Cancel untilt zero  126bf464ec64: P2 M Global Theory Gauss Cancel untilt zero  126bf464ec64
-- statement:
--   The P2 M Global Theory Gauss Cancel untilt zero  126bf464ec64 construction uses the P2 M Global Theory Gauss Cancel untilt zero  126bf464ec64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqualGaussNormTeichmullerCancel.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqualGaussNormTeichmullerCancel.lean#L21-L22

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupMonomialHolderLogConvexStatement
import Definitions.hex_04.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupPowEqPowISupNonnegStatement
import Definitions.hex_45.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisLocallyMonomialStatement
import Definitions.hex_96.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiltRootOfUnityApproxRatioStatement
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcris
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZero
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_b1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqualGaussNormTeichmullerCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.GaussCancel
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_GaussCancel_untilt_zero__126bf464ec64 : (0 : Formalism.Per.Fl l).untilt = 0 := by sorry

alias «GlobalTheory».«GaussCancel».«untilt_zero'» := P2M_GlobalTheory_GaussCancel_untilt_zero__126bf464ec64
