-- Prove2me | Theorems.hex_43.hex_ac.Thm_P2M_GlobalTheory_Proof_eulerE_add_smul_mem_eisenstein_shift_graded_EN_add_smul_mem_shiftE__1f5950d640ec
-- name    : P2M_GlobalTheory_Proof_eulerE_add_smul_mem_eisenstein_shift_graded_EN_add_smul_mem_shiftE__1f5950d640ec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:20:29.088849+00:00
-- url     : https://prove2.me/theorems/43ac008f-6abd-4e31-a9e7-845a76d00f35
-- title:
--   P2 M Global Theory Proof euler E add smul mem eisenstein shift graded EN add smul mem shift E  1f5950d640ec: P2 M Global Theory Proof euler E add smul mem eisenstein shift graded EN add smul mem shift
-- statement:
--   The P2 M Global Theory Proof euler E add smul mem eisenstein shift graded EN add smul mem shift E  1f5950d640ec construction uses the P2 M Global Theory Proof euler E add smul mem eisenstein shift graded EN add smul mem shift E  1f5950d640ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EulerEAddSmulMemEisensteinShiftGraded.lean#L32-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EulerEAddSmulMemEisensteinShiftGraded.lean#L32-L56

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.eulerE_add_smul_mem_eisenstein_shift_graded
open PowerSeries GlobalTheory.BK
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
  {η H : ℕ}
omit [CompleteSpace K]

theorem P2M_GlobalTheory_Proof_eulerE_add_smul_mem_eisenstein_shift_graded_EN_add_smul_mem_shiftE__1f5950d640ec (D : BKDat O K l e a ι η H) (j : ℤ) (x : Vec K a ι)
    (hx : x ∈ shiftE l e j (D.ext (Rpi O K l e))) :
    D.EN x + ((j * e * l : ℤ) : K) • x ∈ shiftE l e (j + 1) (D.ext (Rpi O K l e)) := by sorry

alias «GlobalTheory».«Proof».«eulerE_add_smul_mem_eisenstein_shift_graded».«EN_add_smul_mem_shiftE'» := P2M_GlobalTheory_Proof_eulerE_add_smul_mem_eisenstein_shift_graded_EN_add_smul_mem_shiftE__1f5950d640ec
