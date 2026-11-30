-- Prove2me | solution 1 for GlobalTheory.RatEqui.exists_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:39:35.912132+00:00
-- url     : https://prove2.me/submissions/31068bd3-d1a0-4583-a688-f1d30a041cc8

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
import Definitions.hex_30.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuumStatement
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OmEqPullOfVacuumStatement
import Definitions.hex_45.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneScalarAvoidingMatrixEigenvaluesStatement
import Definitions.hex_1d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorVacuumExactConstantEvenRankStatement
import Definitions.hex_d4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackFirstGroupRationalPointEqSmulStatement
import Definitions.hex_44.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackSecondGroupRationalPointEqDetSmulStatement
import Definitions.hex_9e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddEqOfEven
import Theorems.hex_fe.hex_e9.Thm_Formalism_BasicNotions_Host_conj_sqrtMinusD
import Theorems.hex_44.hex_56.Thm_Formalism_BasicNotions_Host_sqrtMinusD_sq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.RatEqui
namespace GlobalTheory.RatEqui
theorem _root_.solution (D : D7) (u : D.host.E) (hu : u * D.host.conj u = 1) :
    ∃ b : D.host.Eˣ, (b : D.host.E) = u * D.host.conj b := by
  by_cases h : 1 + u = 0
  · have hs : D.host.sqrtMinusD ≠ 0 := by
      intro h0
      have := D.host.sqrtMinusD_sq
      rw [h0] at this
      have hd : (D.host.d : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 D.host.hyp.2.1.ne_zero
      exact hd (by linear_combination this)
    refine ⟨Units.mk0 _ hs, ?_⟩
    rw [Units.val_mk0, D.host.conj_sqrtMinusD]
    linear_combination D.host.sqrtMinusD * h
  · refine ⟨Units.mk0 _ h, ?_⟩
    rw [Units.val_mk0, map_add, map_one]
    linear_combination -hu
end GlobalTheory.RatEqui
