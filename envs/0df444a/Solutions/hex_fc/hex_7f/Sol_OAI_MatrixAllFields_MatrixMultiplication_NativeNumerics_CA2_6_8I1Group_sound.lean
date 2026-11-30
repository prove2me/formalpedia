-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_6_8I1Group_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T12:39:52.882798+00:00
-- url     : https://prove2.me/submissions/45a963b2-c175-403b-b9e0-22a4f341fdf3

import Mathlib
import Definitions.hex_0c.hex_0d.Def_OAIQ254M011
import Definitions.hex_41.hex_ce.Def_OAIQ254M012
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_fe.hex_67.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_mul_sound
import Theorems.hex_8f.hex_ee.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_checkLog_sound
import Theorems.hex_11.hex_7b.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_contains_sound
import Theorems.hex_e5.hex_62.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_finSumBall_sound
import Theorems.hex_b5.hex_b3.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_logTwoBall_sound
import Theorems.hex_59.hex_5a.Thm_OAI_MatrixAllFields_MatrixMultiplication_CompactCertificate_entropyLookup_sound
import Theorems.hex_8e.hex_a7.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_A2_6_8Law_sound
import Theorems.hex_6d.hex_bb.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R10H_sound
import Theorems.hex_90.hex_55.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R11H_sound
import Theorems.hex_51.hex_01.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R12H_sound
import Theorems.hex_e8.hex_ee.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R13H_sound
import Theorems.hex_44.hex_ce.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R14H_sound
import Theorems.hex_68.hex_b0.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R15H_sound
import Theorems.hex_92.hex_9a.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R16H_sound
import Theorems.hex_76.hex_34.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R1MassTerm_sound
import Theorems.hex_0f.hex_74.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R2H_sound
import Theorems.hex_e2.hex_8b.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R3H_sound
import Theorems.hex_0d.hex_2e.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R4H_sound
import Theorems.hex_6b.hex_54.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R5H_sound
import Theorems.hex_19.hex_7f.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R6H_sound
import Theorems.hex_1f.hex_e5.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R7H_sound
import Theorems.hex_ea.hex_5c.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R8H_sound
import Theorems.hex_15.hex_a4.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1R9H_sound
import Theorems.hex_09.hex_02.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA2_6_8I1Singleton_sound
import Theorems.hex_a5.hex_73.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_entropyTerm_ball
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

theorem add_sound {a b : Ball} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) :
    (add a b).Encloses (x + y) := by
  unfold Encloses add
  simp only [Rat.cast_add]
  calc
    _ = |(x - (a.center : ℝ)) + (y - (b.center : ℝ))| := by congr 1; ring
    _ ≤ |x - (a.center : ℝ)| + |y - (b.center : ℝ)| := abs_add_le _ _
    _ ≤ _ := add_le_add hx hy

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
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityA_CapA2_6_8I1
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
lemma CA2_6_8I1R0Raw_sound (a : PairSlot) :
    (CA2_6_8I1R0Raw a).Encloses (CA2_6_8I1R0Value a) := by
  exact residualBall_sound_on (below (shape 2 6 8)) A2_6_8Law (fun u => (stageALaw (shape 2 6 8) u : ℝ)) (Equiv.refl (Fin 3)) 1 (fun u => halfTable u ((Equiv.refl (Fin 3)) 1)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ)) (fun u _ => A2_6_8Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 6 8) (show (shape 2 6 8) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 1) a) 0 a
lemma CA2_6_8I1R0Certificates_valid :
    CA2_6_8I1R0Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_6_8I1R0P_check : ∀ a : PairSlot, contains (CA2_6_8I1R0Raw a) (CA2_6_8I1R0P a) = true := by
  decide +kernel
lemma CA2_6_8I1R0P_sound (a : PairSlot) :
    (CA2_6_8I1R0P a).Encloses (CA2_6_8I1R0Value a) :=
  contains_sound (CA2_6_8I1R0Raw_sound a) (CA2_6_8I1R0P_check a)
lemma CA2_6_8I1R0Terms_sound (a : PairSlot) :
    (CA2_6_8I1R0Terms a).Encloses (Foundation.entropyTerm (CA2_6_8I1R0Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_6_8I1R0Certificates_valid
    (CA2_6_8I1R0CertificateIndex a) (CA2_6_8I1R0P_sound a)
lemma CA2_6_8I1R0Entropy_sound : CA2_6_8I1R0Entropy.Encloses (Foundation.finiteEntropy CA2_6_8I1R0Value) := by
  exact contains_sound (entropyPair_enclosed CA2_6_8I1R0Value CA2_6_8I1R0Terms CA2_6_8I1R0Terms_sound) (by decide +kernel)
lemma CA2_6_8I1R0Mass_sound : CA2_6_8I1R0Mass.Encloses (∑ a, CA2_6_8I1R0Value a) := by
  exact contains_sound (pairSumBall_sound CA2_6_8I1R0P CA2_6_8I1R0Value CA2_6_8I1R0P_sound) (by decide +kernel)
lemma CA2_6_8I1R0MassTermLog_sound : CA2_6_8I1R0MassTermLog.Encloses (Real.log ((∑ a, CA2_6_8I1R0Value a))) := by
  exact checkLog_sound logTwoBall_sound (CA2_6_8I1R0Mass_sound) (w := CA2_6_8I1R0MassTermLogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CA2_6_8I1R0MassTerm_sound : CA2_6_8I1R0MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA2_6_8I1R0Value a))) := by
  exact contains_sound (entropyTerm_ball (CA2_6_8I1R0Mass_sound) CA2_6_8I1R0MassTermLog_sound) (by decide +kernel)
lemma CA2_6_8I1R0H_sound : CA2_6_8I1R0H.Encloses (homogeneousEntropy CA2_6_8I1R0Value) := by
  exact contains_sound (homogeneous_enclosed CA2_6_8I1R0Value CA2_6_8I1R0MassTerm_sound CA2_6_8I1R0Entropy_sound) (by decide +kernel)
lemma CA2_6_8I1R1Raw_sound (a : PairSlot) :
    (CA2_6_8I1R1Raw a).Encloses (CA2_6_8I1R1Value a) := by
  exact residualBall_sound_on (below (shape 2 6 8)) A2_6_8Law (fun u => (stageALaw (shape 2 6 8) u : ℝ)) (Equiv.refl (Fin 3)) 1 (fun u => halfTable u ((Equiv.refl (Fin 3)) 1)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ)) (fun u _ => A2_6_8Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 2 6 8) (show (shape 2 6 8) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 1) a) 1 a
lemma CA2_6_8I1R1Certificates_valid :
    CA2_6_8I1R1Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA2_6_8I1R1P_check : ∀ a : PairSlot, contains (CA2_6_8I1R1Raw a) (CA2_6_8I1R1P a) = true := by
  decide +kernel
lemma CA2_6_8I1R1P_sound (a : PairSlot) :
    (CA2_6_8I1R1P a).Encloses (CA2_6_8I1R1Value a) :=
  contains_sound (CA2_6_8I1R1Raw_sound a) (CA2_6_8I1R1P_check a)
lemma CA2_6_8I1R1Terms_sound (a : PairSlot) :
    (CA2_6_8I1R1Terms a).Encloses (Foundation.entropyTerm (CA2_6_8I1R1Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA2_6_8I1R1Certificates_valid
    (CA2_6_8I1R1CertificateIndex a) (CA2_6_8I1R1P_sound a)
lemma CA2_6_8I1R1Entropy_sound : CA2_6_8I1R1Entropy.Encloses (Foundation.finiteEntropy CA2_6_8I1R1Value) := by
  exact contains_sound (entropyPair_enclosed CA2_6_8I1R1Value CA2_6_8I1R1Terms CA2_6_8I1R1Terms_sound) (by decide +kernel)
lemma CA2_6_8I1R1H_sound : CA2_6_8I1R1H.Encloses (homogeneousEntropy CA2_6_8I1R1Value) := by
  exact contains_sound (homogeneous_enclosed CA2_6_8I1R1Value CA2_6_8I1R1MassTerm_sound CA2_6_8I1R1Entropy_sound) (by decide +kernel)
lemma CA2_6_8I1ResidualEntropies_sound (k : Fin 17) :
    (CA2_6_8I1ResidualEntropies k).Encloses (homogeneousEntropy
      (residualLaw (below (shape 2 6 8)) (fun u => (stageALaw (shape 2 6 8) u : ℝ)) (Equiv.refl (Fin 3)) 1 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ)) k)) := by
  fin_cases k
  · exact CA2_6_8I1R0H_sound
  · exact CA2_6_8I1R1H_sound
  · exact CA2_6_8I1R2H_sound
  · exact CA2_6_8I1R3H_sound
  · exact CA2_6_8I1R4H_sound
  · exact CA2_6_8I1R5H_sound
  · exact CA2_6_8I1R6H_sound
  · exact CA2_6_8I1R7H_sound
  · exact CA2_6_8I1R8H_sound
  · exact CA2_6_8I1R9H_sound
  · exact CA2_6_8I1R10H_sound
  · exact CA2_6_8I1R11H_sound
  · exact CA2_6_8I1R12H_sound
  · exact CA2_6_8I1R13H_sound
  · exact CA2_6_8I1R14H_sound
  · exact CA2_6_8I1R15H_sound
  · exact CA2_6_8I1R16H_sound
lemma CA2_6_8I1Group_sound_oai : CA2_6_8I1Group.Encloses
    (groupedEntropy (below (shape 2 6 8)) (fun u => (stageALaw (shape 2 6 8) u : ℝ)) (Equiv.refl (Fin 3)) 1 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 1) a : ℝ))) := by
  exact contains_sound (Ball.add_sound CA2_6_8I1Singleton_sound
    (finSumBall_sound 17 CA2_6_8I1ResidualEntropies _ CA2_6_8I1ResidualEntropies_sound)) (by decide +kernel)

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_6_8I1Group_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA2_6_8I1Group_sound_oai
