-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_3_11I2_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T12:25:57.579163+00:00
-- url     : https://prove2.me/submissions/2e2fa886-43fa-4435-a7f7-e9806182a060

import Mathlib
import Definitions.hex_0c.hex_0d.Def_OAIQ254M011
import Definitions.hex_41.hex_ce.Def_OAIQ254M012
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_fe.hex_67.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_mul_sound
import Theorems.hex_11.hex_7b.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_contains_sound
import Theorems.hex_e5.hex_62.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_finSumBall_sound
import Theorems.hex_b5.hex_b3.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_logTwoBall_sound
import Theorems.hex_59.hex_5a.Thm_OAI_MatrixAllFields_MatrixMultiplication_CompactCertificate_entropyLookup_sound
import Theorems.hex_81.hex_db.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_A2_3_11Law_sound
import Theorems.hex_45.hex_1e.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2PairH_sound
import Theorems.hex_d4.hex_c3.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R0H_sound
import Theorems.hex_79.hex_5b.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R10H_sound
import Theorems.hex_01.hex_25.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R11H_sound
import Theorems.hex_5d.hex_9f.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R12H_sound
import Theorems.hex_fb.hex_42.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R13H_sound
import Theorems.hex_a9.hex_09.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R14H_sound
import Theorems.hex_02.hex_4f.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R15H_sound
import Theorems.hex_ac.hex_bf.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R16H_sound
import Theorems.hex_d9.hex_ad.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R1H_sound
import Theorems.hex_13.hex_11.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R2H_sound
import Theorems.hex_2e.hex_fa.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R3H_sound
import Theorems.hex_d1.hex_0c.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R4H_sound
import Theorems.hex_fb.hex_ea.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R5H_sound
import Theorems.hex_c7.hex_43.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2R6H_sound
import Theorems.hex_b5.hex_6e.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_3_11I2Singleton_sound
import Theorems.hex_6a.hex_dd.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_halfTable_sound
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

theorem add_sound {a b : Ball} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) :
    (add a b).Encloses (x + y) := by
  unfold Encloses add
  simp only [Rat.cast_add]
  calc
    _ = |(x - (a.center : ℝ)) + (y - (b.center : ℝ))| := by congr 1; ring
    _ ≤ |x - (a.center : ℝ)| + |y - (b.center : ℝ)| := abs_add_le _ _
    _ ≤ _ := add_le_add hx hy

theorem neg_sound {a : Ball} {x : ℝ} (hx : a.Encloses x) :
    (neg a).Encloses (-x) := by
  simpa only [Encloses, neg, Rat.cast_neg, neg_sub_neg, abs_sub_comm] using hx

end Ball

end MatrixMultiplication.AllFieldCertificates

end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_Certificates_SparseContraction
attribute [-instance] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldConstructionData.tagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldFinalState.wordsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.ambientTagFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.ambientTagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.tagsFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section

namespace MatrixMultiplication.AllFieldInitialEntropyCertificate
open AllFieldParameters AllFieldCertificates AllFieldCertificates.Replay
open scoped BigOperators

lemma listSumBall_sound {α : Type*} (xs : List α) (b : α → Ball) (v : α → ℝ)
    (h : ∀ x ∈ xs, (b x).Encloses (v x)) :
    (listSumBall xs b).Encloses ((xs.map v).sum) := by
  induction xs with
  | nil => simpa [listSumBall] using Ball.exact_sound 0
  | cons x xs ih =>
    simpa only [listSumBall, List.foldr_cons, List.map_cons, List.sum_cons] using
      Ball.add_sound (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

end MatrixMultiplication.AllFieldInitialEntropyCertificate

end
end

end MatrixAllFields

namespace MatrixAllFields

open scoped BigOperators Topology Polynomial

section
noncomputable section
namespace MatrixMultiplication.NativeNumerics
open AllFieldParameters AllFieldHistory AllFieldCertificates AllFieldCertificates.Replay
open AllFieldInitialEntropyCertificate
open scoped BigOperators

lemma product_fin6_enclosed (bs : Fin 6 → Fin 6 → Ball) (v : PairSlot → ℝ)
    (h : ∀ i j, (bs i j).Encloses (v (i,j))) :
    (finSumBall 6 (fun i => finSumBall 6 (bs i))).Encloses (∑ s : PairSlot, v s) := by
  rw [Fintype.sum_prod_type]
  exact finSumBall_sound 6 _ _ (fun i => finSumBall_sound 6 _ _ (h i))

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

lemma pairSumBall_sound (bs : PairSlot → Ball) (v : PairSlot → ℝ)
    (h : ∀ a, (bs a).Encloses (v a)) :
    (pairSumBall bs).Encloses (∑ a, v a) := by
  exact product_fin6_enclosed _ _ (fun i j => h (i,j))

lemma entropyPair_enclosed (p : PairSlot → ℝ) (bs : PairSlot → Ball)
    (h : ∀ i, (bs i).Encloses (Foundation.entropyTerm (p i))) :
    (pairSumBall bs).Encloses (Foundation.finiteEntropy p) :=
  pairSumBall_sound _ _ h

lemma residualBall_sound_on {A : Type*} [Fintype A] (support : List Shape)
    (bs : Shape → Ball) (p : Shape → ℝ) (priority : Placement) (position : Fin 3)
    (bq : Shape → A → Ball) (q : Shape → A → ℝ)
    (hp : ∀ u ∈ support, (bs u).Encloses (p u))
    (hq : ∀ u ∈ support, ∀ a, (bq u a).Encloses (q u a)) (k : Fin 17) (a : A) :
    (residualBall support bs priority position bq k a).Encloses
      (residualLaw support p priority position q k a) := by
  apply listSumBall_sound
  intro u hu
  by_cases hk : ¬ designated priority position u ∧ u (priority position) = k.val
  · simpa only [ite_eq_left hk] using Ball.mul_sound (hp u hu) (hq u hu a)
  · simpa only [hk, ite_false, if_false, Rat.cast_zero] using Ball.exact_sound 0

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityA_CapA2_3_11I2
attribute [-instance] _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldConstructionData.tagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldFinalState.wordsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.ambientTagFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.ambientTagsFintype _root_.OAI.MatrixAllFields.MatrixMultiplication.AllFieldHistoryTick.tagsFintype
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
lemma CA2_3_11I2R7Raw_sound (a : PairSlot) :
    (CA2_3_11I2R7Raw a).Encloses (CA2_3_11I2R7Value a) := by
  exact residualBall_sound_on (below (shape 2 3 11)) A2_3_11Law (fun u => (stageALaw (shape 2 3 11) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_3_11Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 3 11) (show (shape 2 3 11) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 7 a
lemma CA2_3_11I2R7Certificates_valid :
    CA2_3_11I2R7Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_3_11I2R7P_check : ∀ a : PairSlot, contains (CA2_3_11I2R7Raw a) (CA2_3_11I2R7P a) = true := by
  decide +kernel
lemma CA2_3_11I2R7P_sound (a : PairSlot) :
    (CA2_3_11I2R7P a).Encloses (CA2_3_11I2R7Value a) :=
  contains_sound (CA2_3_11I2R7Raw_sound a) (CA2_3_11I2R7P_check a)
lemma CA2_3_11I2R7Terms_sound (a : PairSlot) :
    (CA2_3_11I2R7Terms a).Encloses (Foundation.entropyTerm (CA2_3_11I2R7Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_3_11I2R7Certificates_valid
    (CA2_3_11I2R7CertificateIndex a) (CA2_3_11I2R7P_sound a)
lemma CA2_3_11I2R7Entropy_sound : CA2_3_11I2R7Entropy.Encloses (Foundation.finiteEntropy CA2_3_11I2R7Value) := by
  exact contains_sound (entropyPair_enclosed CA2_3_11I2R7Value CA2_3_11I2R7Terms CA2_3_11I2R7Terms_sound) (by decide +kernel)
lemma CA2_3_11I2R7Mass_sound : CA2_3_11I2R7Mass.Encloses (∑ a, CA2_3_11I2R7Value a) := by
  exact contains_sound (pairSumBall_sound CA2_3_11I2R7P CA2_3_11I2R7Value CA2_3_11I2R7P_sound) (by decide +kernel)
lemma CA2_3_11I2R7MassTerm_sound : CA2_3_11I2R7MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_3_11I2R7Value a))) :=
  entropyTerm_zero_ball (CA2_3_11I2R7Mass_sound)
lemma CA2_3_11I2R7H_sound : CA2_3_11I2R7H.Encloses (homogeneousEntropy CA2_3_11I2R7Value) := by
  exact contains_sound (homogeneous_enclosed CA2_3_11I2R7Value CA2_3_11I2R7MassTerm_sound CA2_3_11I2R7Entropy_sound) (by decide +kernel)
lemma CA2_3_11I2R8Raw_sound (a : PairSlot) :
    (CA2_3_11I2R8Raw a).Encloses (CA2_3_11I2R8Value a) := by
  exact residualBall_sound_on (below (shape 2 3 11)) A2_3_11Law (fun u => (stageALaw (shape 2 3 11) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_3_11Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 3 11) (show (shape 2 3 11) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 8 a
lemma CA2_3_11I2R8Certificates_valid :
    CA2_3_11I2R8Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_3_11I2R8P_check : ∀ a : PairSlot, contains (CA2_3_11I2R8Raw a) (CA2_3_11I2R8P a) = true := by
  decide +kernel
lemma CA2_3_11I2R8P_sound (a : PairSlot) :
    (CA2_3_11I2R8P a).Encloses (CA2_3_11I2R8Value a) :=
  contains_sound (CA2_3_11I2R8Raw_sound a) (CA2_3_11I2R8P_check a)
lemma CA2_3_11I2R8Terms_sound (a : PairSlot) :
    (CA2_3_11I2R8Terms a).Encloses (Foundation.entropyTerm (CA2_3_11I2R8Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_3_11I2R8Certificates_valid
    (CA2_3_11I2R8CertificateIndex a) (CA2_3_11I2R8P_sound a)
lemma CA2_3_11I2R8Entropy_sound : CA2_3_11I2R8Entropy.Encloses (Foundation.finiteEntropy CA2_3_11I2R8Value) := by
  exact contains_sound (entropyPair_enclosed CA2_3_11I2R8Value CA2_3_11I2R8Terms CA2_3_11I2R8Terms_sound) (by decide +kernel)
lemma CA2_3_11I2R8Mass_sound : CA2_3_11I2R8Mass.Encloses (∑ a, CA2_3_11I2R8Value a) := by
  exact contains_sound (pairSumBall_sound CA2_3_11I2R8P CA2_3_11I2R8Value CA2_3_11I2R8P_sound) (by decide +kernel)
lemma CA2_3_11I2R8MassTerm_sound : CA2_3_11I2R8MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_3_11I2R8Value a))) :=
  entropyTerm_zero_ball (CA2_3_11I2R8Mass_sound)
lemma CA2_3_11I2R8H_sound : CA2_3_11I2R8H.Encloses (homogeneousEntropy CA2_3_11I2R8Value) := by
  exact contains_sound (homogeneous_enclosed CA2_3_11I2R8Value CA2_3_11I2R8MassTerm_sound CA2_3_11I2R8Entropy_sound) (by decide +kernel)
lemma CA2_3_11I2R9Raw_sound (a : PairSlot) :
    (CA2_3_11I2R9Raw a).Encloses (CA2_3_11I2R9Value a) := by
  exact residualBall_sound_on (below (shape 2 3 11)) A2_3_11Law (fun u => (stageALaw (shape 2 3 11) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A2_3_11Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 3 11) (show (shape 2 3 11) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 9 a
lemma CA2_3_11I2R9Certificates_valid :
    CA2_3_11I2R9Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_3_11I2R9P_check : ∀ a : PairSlot, contains (CA2_3_11I2R9Raw a) (CA2_3_11I2R9P a) = true := by
  decide +kernel
lemma CA2_3_11I2R9P_sound (a : PairSlot) :
    (CA2_3_11I2R9P a).Encloses (CA2_3_11I2R9Value a) :=
  contains_sound (CA2_3_11I2R9Raw_sound a) (CA2_3_11I2R9P_check a)
lemma CA2_3_11I2R9Terms_sound (a : PairSlot) :
    (CA2_3_11I2R9Terms a).Encloses (Foundation.entropyTerm (CA2_3_11I2R9Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_3_11I2R9Certificates_valid
    (CA2_3_11I2R9CertificateIndex a) (CA2_3_11I2R9P_sound a)
lemma CA2_3_11I2R9Entropy_sound : CA2_3_11I2R9Entropy.Encloses (Foundation.finiteEntropy CA2_3_11I2R9Value) := by
  exact contains_sound (entropyPair_enclosed CA2_3_11I2R9Value CA2_3_11I2R9Terms CA2_3_11I2R9Terms_sound) (by decide +kernel)
lemma CA2_3_11I2R9Mass_sound : CA2_3_11I2R9Mass.Encloses (∑ a, CA2_3_11I2R9Value a) := by
  exact contains_sound (pairSumBall_sound CA2_3_11I2R9P CA2_3_11I2R9Value CA2_3_11I2R9P_sound) (by decide +kernel)
lemma CA2_3_11I2R9MassTerm_sound : CA2_3_11I2R9MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_3_11I2R9Value a))) :=
  entropyTerm_zero_ball (CA2_3_11I2R9Mass_sound)
lemma CA2_3_11I2R9H_sound : CA2_3_11I2R9H.Encloses (homogeneousEntropy CA2_3_11I2R9Value) := by
  exact contains_sound (homogeneous_enclosed CA2_3_11I2R9Value CA2_3_11I2R9MassTerm_sound CA2_3_11I2R9Entropy_sound) (by decide +kernel)
lemma CA2_3_11I2ResidualEntropies_sound (k : Fin 17) :
    (CA2_3_11I2ResidualEntropies k).Encloses (homogeneousEntropy
      (residualLaw (below (shape 2 3 11)) (fun u => (stageALaw (shape 2 3 11) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) k)) := by
  fin_cases k
  · exact CA2_3_11I2R0H_sound
  · exact CA2_3_11I2R1H_sound
  · exact CA2_3_11I2R2H_sound
  · exact CA2_3_11I2R3H_sound
  · exact CA2_3_11I2R4H_sound
  · exact CA2_3_11I2R5H_sound
  · exact CA2_3_11I2R6H_sound
  · exact CA2_3_11I2R7H_sound
  · exact CA2_3_11I2R8H_sound
  · exact CA2_3_11I2R9H_sound
  · exact CA2_3_11I2R10H_sound
  · exact CA2_3_11I2R11H_sound
  · exact CA2_3_11I2R12H_sound
  · exact CA2_3_11I2R13H_sound
  · exact CA2_3_11I2R14H_sound
  · exact CA2_3_11I2R15H_sound
  · exact CA2_3_11I2R16H_sound
lemma CA2_3_11I2Group_sound : CA2_3_11I2Group.Encloses
    (groupedEntropy (below (shape 2 3 11)) (fun u => (stageALaw (shape 2 3 11) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ))) := by
  exact contains_sound (Ball.add_sound CA2_3_11I2Singleton_sound
    (finSumBall_sound 17 CA2_3_11I2ResidualEntropies _ CA2_3_11I2ResidualEntropies_sound)) (by decide +kernel)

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
lemma CA2_3_11I2_sound_oai : CA2_3_11I2H.Encloses (stageACapacity (shape 2 3 11) 2) := by
  have hb := contains_sound (Ball.add_sound CA2_3_11I2PairH_sound
    (Ball.neg_sound (Ball.mul_sound
      (by simpa only [Rat.cast_ofNat] using Ball.exact_sound 2) CA2_3_11I2Group_sound)))
    (show contains (.add CA2_3_11I2PairH (.neg (.mul (.exact 2) CA2_3_11I2Group))) CA2_3_11I2H = true by decide +kernel)
  simp only [stageACapacity, nativeCapacity,
    show (2 : Fin 3) ≠ 0 by decide, ite_false, if_false]
  change CA2_3_11I2H.Encloses (homogeneousEntropy CA2_3_11I2PairValue - _)
  simpa only [sub_eq_add_neg] using hb

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_3_11I2_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_3_11I2_sound_oai
