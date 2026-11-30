-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB2_5_1I1ResidualEntropies_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T13:36:04.304705+00:00
-- url     : https://prove2.me/submissions/e2e578ba-bc77-4710-82cb-9167ad16709c

import Mathlib
import Definitions.hex_27.hex_8b.Def_OAIQ254M010
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_8f.hex_ee.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_checkLog_sound
import Theorems.hex_11.hex_7b.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_contains_sound
import Theorems.hex_e5.hex_62.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_finSumBall_sound
import Theorems.hex_b5.hex_b3.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_logTwoBall_sound
import Theorems.hex_59.hex_5a.Thm_OAI_MatrixAllFields_MatrixMultiplication_CompactCertificate_entropyLookup_sound
import Theorems.hex_ef.hex_d4.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R0MassTerm_sound
import Theorems.hex_d7.hex_c1.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R0Terms_sound
import Theorems.hex_1d.hex_f0.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R10P_sound
import Theorems.hex_84.hex_81.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R11H_sound
import Theorems.hex_55.hex_91.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R12H_sound
import Theorems.hex_be.hex_87.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R13H_sound
import Theorems.hex_a2.hex_2d.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R14H_sound
import Theorems.hex_b7.hex_8a.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R15H_sound
import Theorems.hex_13.hex_8d.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R16H_sound
import Theorems.hex_b8.hex_28.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R1P_sound
import Theorems.hex_c2.hex_4b.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R2Raw_sound
import Theorems.hex_65.hex_5a.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R3H_sound
import Theorems.hex_c7.hex_ab.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R4H_sound
import Theorems.hex_33.hex_5d.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R5H_sound
import Theorems.hex_2c.hex_35.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R6H_sound
import Theorems.hex_5d.hex_96.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R7H_sound
import Theorems.hex_31.hex_5b.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R8Raw_sound
import Theorems.hex_6a.hex_87.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CB2_5_1I1R9H_sound
import Theorems.hex_a5.hex_73.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_entropyTerm_ball
import Theorems.hex_92.hex_b0.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_homogeneous_enclosed

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_CertificatesReplay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
namespace MatrixMultiplication.AllFieldCertificates

open MatrixMultiplication.Foundation.RationalLogCertificate

namespace Ball

theorem bounds {b : Ball} {x : ℝ} (h : b.Encloses x) :
    (b.lower : ℝ) ≤ x ∧ x ≤ (b.upper : ℝ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  simp only [lower, upper, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith

end Ball

end MatrixMultiplication.AllFieldCertificates

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SparseContraction
attribute [-instance] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldConstructionData.tagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldFinalState.wordsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.tagsFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate
open scoped BigOperators

lemma entropyTerm_zero_ball {p : ℝ} (hp : (Ball.exact 0).Encloses p) :
    (Ball.exact 0).Encloses (Foundation.entropyTerm p) := by
  have hb := Ball.bounds hp
  have h : p = 0 := by norm_num [Ball.lower, Ball.upper, Ball.exact] at hb <;> linarith
  simp only [h, Foundation.entropyTerm, neg_zero, zero_mul]
  simpa only [Rat.cast_zero] using Ball.exact_sound 0

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate AllFieldNativeCapacity
open scoped BigOperators

lemma entropyFin_enclosed (n : ℕ) (p : Fin n → ℝ) (bs : Fin n → Ball)
    (h : ∀ i, (bs i).Encloses (Foundation.entropyTerm (p i))) :
    (finSumBall n bs).Encloses (Foundation.finiteEntropy p) :=
  finSumBall_sound n _ _ h

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityB_CapB2_5_1I1
attribute [-instance] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldConstructionData.tagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldFinalState.wordsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.tagsFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate AllFieldNativeCapacity
open scoped BigOperators
lemma CB2_5_1I1R0Entropy_sound : CB2_5_1I1R0Entropy.Encloses (Foundation.finiteEntropy CB2_5_1I1R0Value) := by
  exact contains_sound (entropyFin_enclosed 6 CB2_5_1I1R0Value CB2_5_1I1R0Terms CB2_5_1I1R0Terms_sound) (by decide +kernel)
lemma CB2_5_1I1R0H_sound : CB2_5_1I1R0H.Encloses (homogeneousEntropy CB2_5_1I1R0Value) := by
  exact contains_sound (homogeneous_enclosed CB2_5_1I1R0Value CB2_5_1I1R0MassTerm_sound CB2_5_1I1R0Entropy_sound) (by decide +kernel)
lemma CB2_5_1I1R1Certificates_valid :
    CB2_5_1I1R1Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CB2_5_1I1R1Terms_sound (a : Fin 6) :
    (CB2_5_1I1R1Terms a).Encloses (Foundation.entropyTerm (CB2_5_1I1R1Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CB2_5_1I1R1Certificates_valid
    (CB2_5_1I1R1CertificateIndex a) (CB2_5_1I1R1P_sound a)
lemma CB2_5_1I1R1Entropy_sound : CB2_5_1I1R1Entropy.Encloses (Foundation.finiteEntropy CB2_5_1I1R1Value) := by
  exact contains_sound (entropyFin_enclosed 6 CB2_5_1I1R1Value CB2_5_1I1R1Terms CB2_5_1I1R1Terms_sound) (by decide +kernel)
lemma CB2_5_1I1R1Mass_sound : CB2_5_1I1R1Mass.Encloses (∑ a, CB2_5_1I1R1Value a) := by
  exact contains_sound (finSumBall_sound 6 CB2_5_1I1R1P CB2_5_1I1R1Value CB2_5_1I1R1P_sound) (by decide +kernel)
lemma CB2_5_1I1R1MassTermLog_sound : CB2_5_1I1R1MassTermLog.Encloses (Real.log ((∑ a, CB2_5_1I1R1Value a))) := by
  exact checkLog_sound logTwoBall_sound (CB2_5_1I1R1Mass_sound) (w := CB2_5_1I1R1MassTermLogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CB2_5_1I1R1MassTerm_sound : CB2_5_1I1R1MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CB2_5_1I1R1Value a))) := by
  exact contains_sound (entropyTerm_ball (CB2_5_1I1R1Mass_sound) CB2_5_1I1R1MassTermLog_sound) (by decide +kernel)
lemma CB2_5_1I1R1H_sound : CB2_5_1I1R1H.Encloses (homogeneousEntropy CB2_5_1I1R1Value) := by
  exact contains_sound (homogeneous_enclosed CB2_5_1I1R1Value CB2_5_1I1R1MassTerm_sound CB2_5_1I1R1Entropy_sound) (by decide +kernel)
lemma CB2_5_1I1R2Certificates_valid :
    CB2_5_1I1R2Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CB2_5_1I1R2P_check : ∀ a : Fin 6, contains (CB2_5_1I1R2Raw a) (CB2_5_1I1R2P a) = true := by
  decide +kernel
lemma CB2_5_1I1R2P_sound (a : Fin 6) :
    (CB2_5_1I1R2P a).Encloses (CB2_5_1I1R2Value a) :=
  contains_sound (CB2_5_1I1R2Raw_sound a) (CB2_5_1I1R2P_check a)
lemma CB2_5_1I1R2Terms_sound (a : Fin 6) :
    (CB2_5_1I1R2Terms a).Encloses (Foundation.entropyTerm (CB2_5_1I1R2Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CB2_5_1I1R2Certificates_valid
    (CB2_5_1I1R2CertificateIndex a) (CB2_5_1I1R2P_sound a)
lemma CB2_5_1I1R2Entropy_sound : CB2_5_1I1R2Entropy.Encloses (Foundation.finiteEntropy CB2_5_1I1R2Value) := by
  exact contains_sound (entropyFin_enclosed 6 CB2_5_1I1R2Value CB2_5_1I1R2Terms CB2_5_1I1R2Terms_sound) (by decide +kernel)
lemma CB2_5_1I1R2Mass_sound : CB2_5_1I1R2Mass.Encloses (∑ a, CB2_5_1I1R2Value a) := by
  exact contains_sound (finSumBall_sound 6 CB2_5_1I1R2P CB2_5_1I1R2Value CB2_5_1I1R2P_sound) (by decide +kernel)
lemma CB2_5_1I1R2MassTermLog_sound : CB2_5_1I1R2MassTermLog.Encloses (Real.log ((∑ a, CB2_5_1I1R2Value a))) := by
  exact checkLog_sound logTwoBall_sound (CB2_5_1I1R2Mass_sound) (w := CB2_5_1I1R2MassTermLogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CB2_5_1I1R2MassTerm_sound : CB2_5_1I1R2MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CB2_5_1I1R2Value a))) := by
  exact contains_sound (entropyTerm_ball (CB2_5_1I1R2Mass_sound) CB2_5_1I1R2MassTermLog_sound) (by decide +kernel)
lemma CB2_5_1I1R2H_sound : CB2_5_1I1R2H.Encloses (homogeneousEntropy CB2_5_1I1R2Value) := by
  exact contains_sound (homogeneous_enclosed CB2_5_1I1R2Value CB2_5_1I1R2MassTerm_sound CB2_5_1I1R2Entropy_sound) (by decide +kernel)
lemma CB2_5_1I1R8Certificates_valid :
    CB2_5_1I1R8Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CB2_5_1I1R8P_check : ∀ a : Fin 6, contains (CB2_5_1I1R8Raw a) (CB2_5_1I1R8P a) = true := by
  decide +kernel
lemma CB2_5_1I1R8P_sound (a : Fin 6) :
    (CB2_5_1I1R8P a).Encloses (CB2_5_1I1R8Value a) :=
  contains_sound (CB2_5_1I1R8Raw_sound a) (CB2_5_1I1R8P_check a)
lemma CB2_5_1I1R8Terms_sound (a : Fin 6) :
    (CB2_5_1I1R8Terms a).Encloses (Foundation.entropyTerm (CB2_5_1I1R8Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CB2_5_1I1R8Certificates_valid
    (CB2_5_1I1R8CertificateIndex a) (CB2_5_1I1R8P_sound a)
lemma CB2_5_1I1R8Entropy_sound : CB2_5_1I1R8Entropy.Encloses (Foundation.finiteEntropy CB2_5_1I1R8Value) := by
  exact contains_sound (entropyFin_enclosed 6 CB2_5_1I1R8Value CB2_5_1I1R8Terms CB2_5_1I1R8Terms_sound) (by decide +kernel)
lemma CB2_5_1I1R8Mass_sound : CB2_5_1I1R8Mass.Encloses (∑ a, CB2_5_1I1R8Value a) := by
  exact contains_sound (finSumBall_sound 6 CB2_5_1I1R8P CB2_5_1I1R8Value CB2_5_1I1R8P_sound) (by decide +kernel)
lemma CB2_5_1I1R8MassTerm_sound : CB2_5_1I1R8MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CB2_5_1I1R8Value a))) :=
  entropyTerm_zero_ball (CB2_5_1I1R8Mass_sound)
lemma CB2_5_1I1R8H_sound : CB2_5_1I1R8H.Encloses (homogeneousEntropy CB2_5_1I1R8Value) := by
  exact contains_sound (homogeneous_enclosed CB2_5_1I1R8Value CB2_5_1I1R8MassTerm_sound CB2_5_1I1R8Entropy_sound) (by decide +kernel)
lemma CB2_5_1I1R10Certificates_valid :
    CB2_5_1I1R10Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CB2_5_1I1R10Terms_sound (a : Fin 6) :
    (CB2_5_1I1R10Terms a).Encloses (Foundation.entropyTerm (CB2_5_1I1R10Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CB2_5_1I1R10Certificates_valid
    (CB2_5_1I1R10CertificateIndex a) (CB2_5_1I1R10P_sound a)
lemma CB2_5_1I1R10Entropy_sound : CB2_5_1I1R10Entropy.Encloses (Foundation.finiteEntropy CB2_5_1I1R10Value) := by
  exact contains_sound (entropyFin_enclosed 6 CB2_5_1I1R10Value CB2_5_1I1R10Terms CB2_5_1I1R10Terms_sound) (by decide +kernel)
lemma CB2_5_1I1R10Mass_sound : CB2_5_1I1R10Mass.Encloses (∑ a, CB2_5_1I1R10Value a) := by
  exact contains_sound (finSumBall_sound 6 CB2_5_1I1R10P CB2_5_1I1R10Value CB2_5_1I1R10P_sound) (by decide +kernel)
lemma CB2_5_1I1R10MassTerm_sound : CB2_5_1I1R10MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CB2_5_1I1R10Value a))) :=
  entropyTerm_zero_ball (CB2_5_1I1R10Mass_sound)
lemma CB2_5_1I1R10H_sound : CB2_5_1I1R10H.Encloses (homogeneousEntropy CB2_5_1I1R10Value) := by
  exact contains_sound (homogeneous_enclosed CB2_5_1I1R10Value CB2_5_1I1R10MassTerm_sound CB2_5_1I1R10Entropy_sound) (by decide +kernel)
lemma CB2_5_1I1ResidualEntropies_sound_oai (k : Fin 17) :
    (CB2_5_1I1ResidualEntropies k).Encloses (homogeneousEntropy
      (residualLaw (below (shape 2 5 1)) (fun u => (stageBLaw (shape 2 5 1) u : ℝ)) (stageBPriority (shape 2 5 1)) 1 (fun u a => (littleLaw (shape 2 5 1) u ((stageBPriority (shape 2 5 1)) 1) a : ℝ)) k)) := by
  fin_cases k
  · exact CB2_5_1I1R0H_sound
  · exact CB2_5_1I1R1H_sound
  · exact CB2_5_1I1R2H_sound
  · exact CB2_5_1I1R3H_sound
  · exact CB2_5_1I1R4H_sound
  · exact CB2_5_1I1R5H_sound
  · exact CB2_5_1I1R6H_sound
  · exact CB2_5_1I1R7H_sound
  · exact CB2_5_1I1R8H_sound
  · exact CB2_5_1I1R9H_sound
  · exact CB2_5_1I1R10H_sound
  · exact CB2_5_1I1R11H_sound
  · exact CB2_5_1I1R12H_sound
  · exact CB2_5_1I1R13H_sound
  · exact CB2_5_1I1R14H_sound
  · exact CB2_5_1I1R15H_sound
  · exact CB2_5_1I1R16H_sound

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB2_5_1I1ResidualEntropies_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CB2_5_1I1ResidualEntropies_sound_oai
