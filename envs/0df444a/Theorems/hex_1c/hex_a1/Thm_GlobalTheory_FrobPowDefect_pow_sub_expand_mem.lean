-- Prove2me | Theorems.hex_1c.hex_a1.Thm_GlobalTheory_FrobPowDefect_pow_sub_expand_mem
-- name    : GlobalTheory.FrobPowDefect.pow_sub_expand_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:54:01.148494+00:00
-- url     : https://prove2.me/theorems/1ca188e7-f54c-5e59-8a00-e1ac7061f46e
-- title:
--   Frob Pow Defect: pow sub expand mem
-- statement:
--   The Frob Pow Defect construction uses the pow sub expand mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmLevelOneDefectFrobeniusPow.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmLevelOneDefectFrobeniusPow.lean#L33-L51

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

theorem GlobalTheory.FrobPowDefect.pow_sub_expand_mem (p : ℕ) [Fact p.Prime] {B : Type} [CommRing B] (t : B →+* B)
    (ht : ∀ b, (p : B) ∣ t b - b ^ p) (hu : ¬IsUnit (p : B)) {τ : Type} (w : MvPowerSeries τ B)
    (α : τ →₀ ℕ) :
    coeff α (w ^ p - expand p (Fact.out : p.Prime).ne_zero (map t w)) ∈
      Ideal.span {(p : B)} := by sorry
