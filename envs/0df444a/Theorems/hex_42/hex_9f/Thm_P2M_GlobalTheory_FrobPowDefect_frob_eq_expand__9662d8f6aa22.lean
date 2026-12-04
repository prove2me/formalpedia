-- Prove2me | Theorems.hex_42.hex_9f.Thm_P2M_GlobalTheory_FrobPowDefect_frob_eq_expand__9662d8f6aa22
-- name    : P2M_GlobalTheory_FrobPowDefect_frob_eq_expand__9662d8f6aa22
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:37:51.012107+00:00
-- url     : https://prove2.me/theorems/429f671b-6391-5b19-be7e-e3ae0bcc3ce0
-- title:
--   P2 M Global Theory Frob Pow Defect frob eq expand  9662d8f6aa22: P2 M Global Theory Frob Pow Defect frob eq expand  9662d8f6aa22
-- statement:
--   The P2 M Global Theory Frob Pow Defect frob eq expand  9662d8f6aa22 construction uses the P2 M Global Theory Frob Pow Defect frob eq expand  9662d8f6aa22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmLevelOneDefectFrobeniusPow.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmLevelOneDefectFrobeniusPow.lean#L111-L113

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_bb.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubIn
import Definitions.hex_cc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmulSucc
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupFormalChartEvNatMultipleEqConvPowerStatement
import Definitions.hex_db.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmLevelOneDefectFrobeniusPow
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobPowDefect
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]

theorem P2M_GlobalTheory_FrobPowDefect_frob_eq_expand__9662d8f6aa22 (p : ℕ) (hp : p ≠ 0) {σ : Type} (s : Q →+* Q) (f : MvPowerSeries σ Q) :
    frob p s f = expand p hp (map s f) := by sorry

alias «GlobalTheory».«FrobPowDefect».«frob_eq_expand'» := P2M_GlobalTheory_FrobPowDefect_frob_eq_expand__9662d8f6aa22
