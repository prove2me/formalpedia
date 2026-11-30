-- Prove2me | solution 1 for OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA1_5_10I2_sound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-11T11:58:44.805738+00:00
-- url     : https://prove2.me/submissions/79eeab77-f795-4c29-a19f-c99c39508c3a

import Mathlib
import Definitions.hex_26.hex_75.Def_OAIQ254M007
import Definitions.hex_0c.hex_0d.Def_OAIQ254M011
import Theorems.hex_06.hex_c9.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_exact_sound
import Theorems.hex_fe.hex_67.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Ball_mul_sound
import Theorems.hex_8f.hex_ee.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_checkLog_sound
import Theorems.hex_11.hex_7b.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldCertificates_Replay_contains_sound
import Theorems.hex_b5.hex_b3.Thm_OAI_MatrixAllFields_MatrixMultiplication_AllFieldInitialEntropyCertificate_logTwoBall_sound
import Theorems.hex_59.hex_5a.Thm_OAI_MatrixAllFields_MatrixMultiplication_CompactCertificate_entropyLookup_sound
import Theorems.hex_7f.hex_15.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_A1_5_10Law_sound
import Theorems.hex_ce.hex_63.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2PairEntropy_sound
import Theorems.hex_e0.hex_99.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2PairMassTerm_sound
import Theorems.hex_b4.hex_fe.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R0H_sound
import Theorems.hex_92.hex_2e.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R10H_sound
import Theorems.hex_fa.hex_83.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R11H_sound
import Theorems.hex_e7.hex_6a.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R12H_sound
import Theorems.hex_a0.hex_2b.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R13H_sound
import Theorems.hex_65.hex_94.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R14H_sound
import Theorems.hex_ae.hex_54.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R15H_sound
import Theorems.hex_2c.hex_c0.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R16H_sound
import Theorems.hex_ea.hex_6a.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R1H_sound
import Theorems.hex_3b.hex_97.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R3H_sound
import Theorems.hex_98.hex_1e.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R4H_sound
import Theorems.hex_d3.hex_db.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R5H_sound
import Theorems.hex_65.hex_1c.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R6H_sound
import Theorems.hex_f3.hex_c5.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R7H_sound
import Theorems.hex_ef.hex_98.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R8H_sound
import Theorems.hex_d8.hex_18.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2R9H_sound
import Theorems.hex_3a.hex_72.Thm_OAI_MatrixAllFields_MatrixMultiplication_NativeNumerics_CA1_5_10I2Singleton_sound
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

lemma finSumBall_sound (n : ℕ) (b : Fin n → Ball) (v : Fin n → ℝ)
    (h : ∀ i, (b i).Encloses (v i)) :
    (finSumBall n b).Encloses (∑ i, v i) := by
  induction n with
  | zero => simpa [finSumBall] using Ball.exact_sound 0
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact Ball.add_sound (h 0) (ih _ _ (fun i => h i.succ))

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
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityA_CapA1_5_10I2Pair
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
lemma CA1_5_10I2PairH_sound : CA1_5_10I2PairH.Encloses (homogeneousEntropy CA1_5_10I2PairValue) := by
  exact contains_sound (homogeneous_enclosed CA1_5_10I2PairValue CA1_5_10I2PairMassTerm_sound CA1_5_10I2PairEntropy_sound) (by decide +kernel)

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

section
-- module Solutions.OAIQ254_MF.MatrixFields_CapacityA_CapA1_5_10I2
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
lemma CA1_5_10I2R2Raw_sound (a : PairSlot) :
    (CA1_5_10I2R2Raw a).Encloses (CA1_5_10I2R2Value a) := by
  exact residualBall_sound_on (below (shape 1 5 10)) A1_5_10Law (fun u => (stageALaw (shape 1 5 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u => halfTable u ((Equiv.refl (Fin 3)) 2)) (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) (fun u _ => A1_5_10Law_sound u) (fun u hu a => halfTable_sound u (stageA_children_size (shape 1 5 10) (show (shape 1 5 10) ∈ positiveInitial by decide +kernel) u hu) ((Equiv.refl (Fin 3)) 2) a) 2 a
lemma CA1_5_10I2R2Certificates_valid :
    CA1_5_10I2R2Certificates.all (fun c => c.check logTwoBall) = true := by decide +kernel
lemma CA1_5_10I2R2P_check : ∀ a : PairSlot, contains (CA1_5_10I2R2Raw a) (CA1_5_10I2R2P a) = true := by
  decide +kernel
lemma CA1_5_10I2R2P_sound (a : PairSlot) :
    (CA1_5_10I2R2P a).Encloses (CA1_5_10I2R2Value a) :=
  contains_sound (CA1_5_10I2R2Raw_sound a) (CA1_5_10I2R2P_check a)
lemma CA1_5_10I2R2Terms_sound (a : PairSlot) :
    (CA1_5_10I2R2Terms a).Encloses (Foundation.entropyTerm (CA1_5_10I2R2Value a)) :=
  CompactCertificate.entropyLookup_sound logTwoBall_sound CA1_5_10I2R2Certificates_valid
    (CA1_5_10I2R2CertificateIndex a) (CA1_5_10I2R2P_sound a)
lemma CA1_5_10I2R2Entropy_sound : CA1_5_10I2R2Entropy.Encloses (Foundation.finiteEntropy CA1_5_10I2R2Value) := by
  exact contains_sound (entropyPair_enclosed CA1_5_10I2R2Value CA1_5_10I2R2Terms CA1_5_10I2R2Terms_sound) (by decide +kernel)
lemma CA1_5_10I2R2Mass_sound : CA1_5_10I2R2Mass.Encloses (∑ a, CA1_5_10I2R2Value a) := by
  exact contains_sound (pairSumBall_sound CA1_5_10I2R2P CA1_5_10I2R2Value CA1_5_10I2R2P_sound) (by decide +kernel)
lemma CA1_5_10I2R2MassTermLog_sound : CA1_5_10I2R2MassTermLog.Encloses (Real.log ((∑ a, CA1_5_10I2R2Value a))) := by
  exact checkLog_sound logTwoBall_sound (CA1_5_10I2R2Mass_sound) (w := CA1_5_10I2R2MassTermLogWitness) (by
    simp only [checkLog, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel⟩)
lemma CA1_5_10I2R2MassTerm_sound : CA1_5_10I2R2MassTerm.Encloses (Foundation.entropyTerm ((∑ a, CA1_5_10I2R2Value a))) := by
  exact contains_sound (entropyTerm_ball (CA1_5_10I2R2Mass_sound) CA1_5_10I2R2MassTermLog_sound) (by decide +kernel)
lemma CA1_5_10I2R2H_sound : CA1_5_10I2R2H.Encloses (homogeneousEntropy CA1_5_10I2R2Value) := by
  exact contains_sound (homogeneous_enclosed CA1_5_10I2R2Value CA1_5_10I2R2MassTerm_sound CA1_5_10I2R2Entropy_sound) (by decide +kernel)
lemma CA1_5_10I2ResidualEntropies_sound (k : Fin 17) :
    (CA1_5_10I2ResidualEntropies k).Encloses (homogeneousEntropy
      (residualLaw (below (shape 1 5 10)) (fun u => (stageALaw (shape 1 5 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ)) k)) := by
  fin_cases k
  · exact CA1_5_10I2R0H_sound
  · exact CA1_5_10I2R1H_sound
  · exact CA1_5_10I2R2H_sound
  · exact CA1_5_10I2R3H_sound
  · exact CA1_5_10I2R4H_sound
  · exact CA1_5_10I2R5H_sound
  · exact CA1_5_10I2R6H_sound
  · exact CA1_5_10I2R7H_sound
  · exact CA1_5_10I2R8H_sound
  · exact CA1_5_10I2R9H_sound
  · exact CA1_5_10I2R10H_sound
  · exact CA1_5_10I2R11H_sound
  · exact CA1_5_10I2R12H_sound
  · exact CA1_5_10I2R13H_sound
  · exact CA1_5_10I2R14H_sound
  · exact CA1_5_10I2R15H_sound
  · exact CA1_5_10I2R16H_sound
lemma CA1_5_10I2Group_sound : CA1_5_10I2Group.Encloses
    (groupedEntropy (below (shape 1 5 10)) (fun u => (stageALaw (shape 1 5 10) u : ℝ)) (Equiv.refl (Fin 3)) 2 (fun u a => (halfLaw u ((Equiv.refl (Fin 3)) 2) a : ℝ))) := by
  exact contains_sound (Ball.add_sound CA1_5_10I2Singleton_sound
    (finSumBall_sound 17 CA1_5_10I2ResidualEntropies _ CA1_5_10I2ResidualEntropies_sound)) (by decide +kernel)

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
lemma CA1_5_10I2_sound_oai : CA1_5_10I2H.Encloses (stageACapacity (shape 1 5 10) 2) := by
  have hb := contains_sound (Ball.add_sound CA1_5_10I2PairH_sound
    (Ball.neg_sound (Ball.mul_sound
      (by simpa only [Rat.cast_ofNat] using Ball.exact_sound 2) CA1_5_10I2Group_sound)))
    (show contains (.add CA1_5_10I2PairH (.neg (.mul (.exact 2) CA1_5_10I2Group))) CA1_5_10I2H = true by decide +kernel)
  unfold CA1_5_10I2PairValue at hb
  simpa only [stageACapacity, nativeCapacity,
    show (2 : Fin 3) ≠ 0 by decide, ite_false, if_false, sub_eq_add_neg] using hb

end MatrixMultiplication.NativeNumerics

end
end

end MatrixAllFields

end OAI
end

theorem solution : type_of% @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA1_5_10I2_sound_oai := @OAI.MatrixAllFields.MatrixMultiplication.NativeNumerics.CA1_5_10I2_sound_oai
