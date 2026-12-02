-- Prove2me | solution 1 for JakulinBratko.eq3_mutual_information
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:29:59.101224+00:00
-- url     : https://prove2.me/submissions/e4a0afbb-9729-445d-90fc-bf8f06531628

import Definitions.hex_a0.hex_cc.Def_JakulinBratko_IsLaw
import Definitions.hex_29.hex_f2.Def_JakulinBratko_I
import Definitions.hex_0a.hex_8d.Def_JakulinBratko_condEntSum
import Definitions.hex_bd.hex_6c.Def_JakulinBratko_miSum

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace P2M09d109JakulinKL
open JakulinBratko
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- `H(∅) = 0`: the empty set of attributes has a single assignment of total mass one. -/
lemma H_empty (P : (∀ i, α i) → ℝ) (hP : IsLaw P) : H P ∅ = 0 := by
  have h1 : ∀ s : (∀ i : (∅ : Finset ι), α i),
      (∑ a with (∅ : Finset ι).restrict a = s, P a) = 1 := by
    intro s
    have hfil : Finset.univ.filter (fun a : (∀ i, α i) => (∅ : Finset ι).restrict a = s)
        = Finset.univ := by
      refine Finset.filter_true_of_mem (fun a _ => ?_)
      funext i
      exact ((Finset.eq_empty_iff_forall_notMem.mp rfl) (i : ι) i.2).elim
    simpa [hfil] using hP.2
  simp [H, marg, h1, Real.logb_one]


lemma sum_marg_function (P : (∀ i, α i) → ℝ) (S : Finset ι)
    (f : (∀ i : S, α i) → ℝ) :
    (∑ s, marg P S s * f s) = ∑ a, P a * f (S.restrict a) := by
  classical
  simp only [marg, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp

lemma H_full (P : (∀ i, α i) → ℝ) (S : Finset ι) :
    H P S = -∑ a, P a * Real.logb 2 (marg P S (S.restrict a)) := by
  exact congrArg Neg.neg (sum_marg_function P S (fun s => Real.logb 2 (marg P S s)))

lemma marg_pos_of_pos (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (S : Finset ι) (a : ∀ i, α i) (ha : 0 < P a) :
    0 < marg P S (fun i => a i) := by
  apply lt_of_lt_of_le ha
  exact Finset.single_le_sum (fun b hb => hP.1 b) (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)

lemma chain_rule (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (R Y : Finset ι) :
    condEntSum P R Y = H P (R ∪ Y) - H P Y := by
  classical
  unfold condEntSum
  rw [sum_marg_function, H_full, H_full]
  change -(∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i) / marg P Y (fun i => a i))) =
    -(∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i))) -
      -(∑ a, P a * Real.logb 2 (marg P Y (fun i => a i)))
  have hsum : (∑ a, P a * Real.logb 2
      (marg P (R ∪ Y) (fun i => a i) / marg P Y (fun i => a i))) =
      (∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i))) -
        ∑ a, P a * Real.logb 2 (marg P Y (fun i => a i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hzero : P a = 0
    · simp [hzero]
    · have hp : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm hzero)
      rw [Real.logb_div (ne_of_gt (marg_pos_of_pos P hP (R ∪ Y) a hp))
        (ne_of_gt (marg_pos_of_pos P hP Y a hp))]
      ring
  rw [hsum]
  ring

lemma mi_entropy (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (R Y : Finset ι) :
    miSum P R Y = H P R + H P Y - H P (R ∪ Y) := by
  classical
  unfold miSum
  rw [sum_marg_function, H_full, H_full, H_full]
  change (∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i) /
    (marg P R (fun i => a i) * marg P Y (fun i => a i)))) =
      -(∑ a, P a * Real.logb 2 (marg P R (fun i => a i))) +
      -(∑ a, P a * Real.logb 2 (marg P Y (fun i => a i))) -
      -(∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i)))
  have hsum : (∑ a, P a * Real.logb 2
      (marg P (R ∪ Y) (fun i => a i) /
        (marg P R (fun i => a i) * marg P Y (fun i => a i)))) =
      (∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i))) -
        ∑ a, P a * Real.logb 2 (marg P R (fun i => a i)) -
        ∑ a, P a * Real.logb 2 (marg P Y (fun i => a i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hzero : P a = 0
    · simp [hzero]
    · have hp : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm hzero)
      have hR := ne_of_gt (marg_pos_of_pos P hP R a hp)
      have hY := ne_of_gt (marg_pos_of_pos P hP Y a hp)
      rw [Real.logb_div (ne_of_gt (marg_pos_of_pos P hP (R ∪ Y) a hp))
        (mul_ne_zero hR hY), Real.logb_mul hR hY]
      ring
  rw [hsum]
  ring


end P2M09d109JakulinKL
namespace P2M09d109JakulinKL
open JakulinBratko
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

lemma marg_nonneg (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (S : Finset ι) (s : ∀ i : S, α i) : 0 ≤ marg P S s :=
  Finset.sum_nonneg (fun a ha => hP.1 a)

lemma marg_sum_one (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (S : Finset ι) :
    (∑ s, marg P S s) = 1 := by
  have h := sum_marg_function P S (fun _ => 1)
  simpa [hP.2] using h

lemma marg_le_of_subset (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    {R S : Finset ι} (hRS : R ⊆ S) (s : ∀ i : S, α i) :
    marg P S s ≤ marg P R (Finset.restrict₂ hRS s) := by
  unfold marg
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
    funext i
    exact congrFun (Finset.mem_filter.mp ha).2 ⟨i.val, hRS i.property⟩
  · intro a ha hnot
    exact hP.1 a

noncomputable def unionEquiv (R Y : Finset ι) (hRY : Disjoint R Y) :
    ((∀ i : R, α i) × (∀ i : Y, α i)) ≃ (∀ i : ↥(R ∪ Y), α i) where
  toFun := fun p i =>
    if hi : i.val ∈ R then p.1 ⟨i.val, hi⟩
    else p.2 ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi⟩
  invFun := fun z => (Finset.restrict₂ Finset.subset_union_left z,
    Finset.restrict₂ Finset.subset_union_right z)
  left_inv := by
    intro p
    apply Prod.ext
    · funext i
      change (if hi : i.val ∈ R then _ else _) = p.1 i
      rw [dif_pos i.property]
    · funext i
      have hi : i.val ∉ R := fun hi => Finset.disjoint_left.mp hRY hi i.property
      change (if hi : i.val ∈ R then _ else _) = p.2 i
      rw [dif_neg hi]
  right_inv := by
    intro z
    funext i
    change (if hi : i.val ∈ R then _ else _) = z i
    split <;> rfl

lemma product_marg_sum (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (R Y : Finset ι) (hRY : Disjoint R Y) :
    (∑ z : (∀ i : ↥(R ∪ Y), α i),
      marg P R (Finset.restrict₂ Finset.subset_union_left z) *
        marg P Y (Finset.restrict₂ Finset.subset_union_right z)) = 1 := by
  let e := unionEquiv (α := α) R Y hRY
  have hR (p : (∀ i : R, α i) × (∀ i : Y, α i)) :
      Finset.restrict₂ Finset.subset_union_left (e p) = p.1 :=
    congrArg Prod.fst (e.left_inv p)
  have hY (p : (∀ i : R, α i) × (∀ i : Y, α i)) :
      Finset.restrict₂ Finset.subset_union_right (e p) = p.2 :=
    congrArg Prod.snd (e.left_inv p)
  calc
    _ = ∑ p : (∀ i : R, α i) × (∀ i : Y, α i),
        marg P R p.1 * marg P Y p.2 := by
      apply (Fintype.sum_equiv e _ _ ?_).symm
      intro p
      rw [hR, hY]
    _ = (∑ r, marg P R r) * (∑ y, marg P Y y) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ = 1 := by rw [marg_sum_one P hP R, marg_sum_one P hP Y]; ring

end P2M09d109JakulinKL
namespace P2M09d109JakulinKL
open JakulinBratko
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

lemma gibbs {Z : Type*} [Fintype Z] [DecidableEq Z] (m q : Z → ℝ)
    (hm : ∀ z : Z, 0 ≤ m z) (hq : ∀ z : Z, 0 ≤ q z) (hm1 : ∑ z : Z, m z = 1) (hq1 : ∑ z : Z, q z = 1)
    (hsupp : ∀ z : Z, 0 < m z → 0 < q z) :
    0 ≤ ∑ z : Z, m z * Real.log (m z / q z) ∧
      ((∑ z : Z, m z * Real.log (m z / q z) = 0) → m = q) := by
  classical
  have hper : ∀ z : Z, m z - q z ≤ m z * Real.log (m z / q z) := by
    intro z
    by_cases hmz : m z = 0
    · rw [hmz]
      simp only [zero_mul, zero_sub]
      linarith [hq z]
    · have hmp : 0 < m z := lt_of_le_of_ne (hm z) (Ne.symm hmz)
      have hqp : 0 < q z := hsupp z hmp
      have h1 := Real.log_le_sub_one_of_pos (div_pos hqp hmp)
      have h2 : m z * Real.log (m z / q z) = -m z * Real.log (q z / m z) := by
        rw [Real.log_div (ne_of_gt hmp) (ne_of_gt hqp)]
        rw [Real.log_div (ne_of_gt hqp) (ne_of_gt hmp)]
        ring
      have h3 : m z * (q z / m z - 1) = q z - m z := by
        field_simp [hmp]
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hmp), h3]
  constructor
  · have hsum : (∑ z : Z, (m z - q z)) ≤ ∑ z : Z, m z * Real.log (m z / q z) := by
      refine Finset.sum_le_sum (fun z hz => hper z)
    rw [Finset.sum_sub_distrib, hm1, hq1] at hsum
    simpa using hsum
  · intro h
    funext z
    have hterm : m z * Real.log (m z / q z) = m z - q z := by
      have hnonneg : ∀ w : Z, 0 ≤ m w * Real.log (m w / q w) - (m w - q w) := by
        intro w
        linarith [hper w]
      have hsum0 : (∑ w : Z, (m w * Real.log (m w / q w) - (m w - q w))) = 0 := by
        rw [Finset.sum_sub_distrib, h, Finset.sum_sub_distrib, hm1, hq1]
        ring
      have hz0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w hw => hnonneg w)).mp hsum0 z (Finset.mem_univ z)
      linarith
    by_cases hmz : m z = 0
    · rw [hmz] at hterm ⊢
      linarith
    · have hmp : 0 < m z := lt_of_le_of_ne (hm z) (Ne.symm hmz)
      have hqp : 0 < q z := hsupp z hmp
      by_contra hne
      have hne' : q z / m z ≠ 1 := by
        intro hq
        apply hne
        have : q z = m z := by
          have hq1' : q z / m z * m z = 1 * m z := congrArg (fun t => t * m z) hq
          rwa [div_mul_cancel₀ (q z) hmz, one_mul] at hq1'
        exact this.symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hqp hmp) hne'
      have h2 : m z * Real.log (m z / q z) = -m z * Real.log (q z / m z) := by
        rw [Real.log_div (ne_of_gt hmp) (ne_of_gt hqp)]
        rw [Real.log_div (ne_of_gt hqp) (ne_of_gt hmp)]
        ring
      have h3 : m z * (q z / m z - 1) = q z - m z := by
        field_simp [hmp]
      have hmul : m z * Real.log (q z / m z) < m z * (q z / m z - 1) :=
        mul_lt_mul_of_pos_left hlt hmp
      rw [h2] at hterm
      nlinarith [hterm, hmul, h3]


lemma mi_nonneg_independence (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (R Y : Finset ι) (hRY : Disjoint R Y) :
    0 ≤ miSum P R Y ∧
      (miSum P R Y = 0 ↔ ∀ z : (∀ i : ↥(R ∪ Y), α i),
        marg P (R ∪ Y) z =
          marg P R (Finset.restrict₂ Finset.subset_union_left z) *
            marg P Y (Finset.restrict₂ Finset.subset_union_right z)) := by
  classical
  let m := marg P (R ∪ Y)
  let q := fun z : (∀ i : ↥(R ∪ Y), α i) =>
    marg P R (Finset.restrict₂ Finset.subset_union_left z) *
      marg P Y (Finset.restrict₂ Finset.subset_union_right z)
  have hm (z) : 0 ≤ m z := marg_nonneg P hP (R ∪ Y) z
  have hq (z) : 0 ≤ q z :=
    mul_nonneg (marg_nonneg P hP R _) (marg_nonneg P hP Y _)
  have hsupp (z) (hz : 0 < m z) : 0 < q z :=
    mul_pos (lt_of_lt_of_le hz (marg_le_of_subset P hP Finset.subset_union_left z))
      (lt_of_lt_of_le hz (marg_le_of_subset P hP Finset.subset_union_right z))
  have hg := gibbs m q hm hq (marg_sum_one P hP (R ∪ Y)) (product_marg_sum P hP R Y hRY) hsupp
  have hMI : miSum P R Y = (∑ z, m z * Real.log (m z / q z)) / Real.log 2 := by
    dsimp [m, q]
    simp only [miSum, Real.logb, mul_div_assoc, Finset.sum_div]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [hMI]
    exact div_nonneg hg.1 hlog.le
  · constructor
    · intro h
      rw [hMI] at h
      have hn := congrArg (fun t : ℝ => t * Real.log 2) h
      rw [div_mul_cancel₀ _ (ne_of_gt hlog), zero_mul] at hn
      have he := hg.2 hn
      intro z
      exact congrFun he z
    · intro h
      change ∀ z, m z = q z at h
      change (∑ z, m z * Real.logb 2 (m z / q z)) = 0
      apply Finset.sum_eq_zero
      intro z hz
      rw [h z]
      by_cases hq0 : q z = 0
      · simp [hq0]
      · simp [div_self hq0]

end P2M09d109JakulinKL
open JakulinBratko P2M09d109JakulinKL


theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (P : (∀ i, α i) → ℝ) (hP : IsLaw P) :
    (∀ R Y : Finset ι, Disjoint R Y →
      miSum P R Y = H P R + H P Y - H P (R ∪ Y) ∧
      miSum P R Y = H P R - condEntSum P R Y ∧
      miSum P R Y = miSum P Y R ∧
      miSum P R Y = H P Y - condEntSum P Y R ∧
      0 ≤ miSum P R Y ∧
      (miSum P R Y = 0 ↔ ∀ z : (∀ i : ↥(R ∪ Y), α i),
        marg P (R ∪ Y) z =
          marg P R (Finset.restrict₂ Finset.subset_union_left z) *
            marg P Y (Finset.restrict₂ Finset.subset_union_right z))) ∧
    ∀ A B : ι, A ≠ B → I P {A, B} = miSum P {A} {B}  := by
  classical
  constructor
  · intro R Y hRY
    have hmi := mi_entropy P hP R Y
    have hmis := mi_entropy P hP Y R
    have hc := chain_rule P hP R Y
    have hcs := chain_rule P hP Y R
    have hU : Y ∪ R = R ∪ Y := Finset.union_comm Y R
    rw [hU] at hmis hcs
    have hn := mi_nonneg_independence P hP R Y hRY
    exact ⟨hmi, by linarith, by linarith, by linarith, hn.1, hn.2⟩
  · intro A B hAB
    have hpow : ({B} : Finset ι).powerset = {∅, {B}} := by
      ext T
      simp [Finset.mem_powerset, Finset.subset_singleton_iff]
    have hI : I P {A, B} = H P {A} + H P {B} - H P {A, B} := by
      simp [I, Finset.sum_powerset_insert, hpow, hAB, H_empty P hP]
      <;> ring
    rw [mi_entropy P hP]
    simpa [Finset.singleton_union, Finset.union_singleton, Finset.pair_comm] using hI

#print axioms solution
