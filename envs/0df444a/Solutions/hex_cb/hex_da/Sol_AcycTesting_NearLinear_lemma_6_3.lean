-- Prove2me | solution 1 for AcycTesting.NearLinear.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T11:00:42.901704+00:00
-- url     : https://prove2.me/submissions/8358fc87-49a7-4dff-8c09-c4c5e9eaa998

import Mathlib
import Definitions.hex_64.hex_01.Def_AcycTesting_NearLinear_Forests

set_option autoImplicit false

namespace AcycTesting.NearLinear

open Finset

section SP
variable {c : ℕ}

open Classical in
/-- Admissible collections. -/
noncomputable def admis (J : Finset (Fin c)) : Finset (Finset (Finset (Fin c))) :=
  (J.powerset.powerset).filter (fun C => (∀ I ∈ C, 2 ≤ I.card) ∧
      (C : Set (Finset (Fin c))).PairwiseDisjoint id)

lemma phi_def (w : Finset (Fin c) → ℝ) (J : Finset (Fin c)) :
    signedPartition w J = ∑ C ∈ admis J, ∏ I ∈ C, w I := by
  classical
  unfold signedPartition admis
  simp only [sum_filter]
  rw [bind_pure_comp]
  erw [Finset.fmap_def]
  erw [sum_image (fun a _ b _ h => Finset.coe_injective h)]
  apply sum_congr rfl
  intro C _
  simp only [mem_coe, toFinset_coe]

lemma mem_admis (J : Finset (Fin c)) (C : Finset (Finset (Fin c))) :
    C ∈ admis J ↔ (∀ I ∈ C, I ⊆ J) ∧ (∀ I ∈ C, 2 ≤ I.card) ∧
      (C : Set (Finset (Fin c))).PairwiseDisjoint id := by
  classical
  unfold admis
  rw [mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun I hI => mem_powerset.1 (h1 hI), h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun I hI => mem_powerset.2 (h1 I hI), h2, h3⟩

lemma not_mem_of_admis_sdiff {J I : Finset (Fin c)} (hI : 2 ≤ I.card)
    {C : Finset (Finset (Fin c))} (hC : C ∈ admis (J \ I)) : I ∉ C := by
  intro h
  have hsub := ((mem_admis _ _).1 hC).1 I h
  have hd : Disjoint I I := (subset_sdiff.1 hsub).2
  rw [disjoint_self_iff_empty] at hd
  rw [hd] at hI; simp at hI

lemma sum_contains {β : Type*} [AddCommMonoid β] (J I : Finset (Fin c)) (hIJ : I ⊆ J)
    (hI : 2 ≤ I.card) (F : Finset (Finset (Fin c)) → β) :
    ∑ C ∈ (admis J).filter (fun C => I ∈ C), F C = ∑ C' ∈ admis (J \ I), F (insert I C') := by
  symm
  apply sum_nbij' (fun C' => insert I C') (fun C => C.erase I)
  · intro C' hC'
    have hC'm := (mem_admis _ _).1 hC'
    rw [mem_filter]
    refine ⟨?_, mem_insert_self _ _⟩
    rw [mem_admis]
    refine ⟨?_, ?_, ?_⟩
    · intro K hK
      rcases mem_insert.1 hK with rfl | hK
      · exact hIJ
      · exact (subset_sdiff.1 (hC'm.1 K hK)).1
    · intro K hK
      rcases mem_insert.1 hK with rfl | hK
      · exact hI
      · exact hC'm.2.1 K hK
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨hC'm.2.2, fun K hK _ => ?_⟩
      exact (subset_sdiff.1 (hC'm.1 K hK)).2.symm
  · intro C hC
    rw [mem_filter] at hC
    have hCm := (mem_admis _ _).1 hC.1
    rw [mem_admis]
    refine ⟨?_, ?_, ?_⟩
    · intro K hK
      rw [mem_erase] at hK
      rw [subset_sdiff]
      exact ⟨hCm.1 K hK.2, hCm.2.2 hK.2 hC.2 hK.1⟩
    · intro K hK; exact hCm.2.1 K (mem_of_mem_erase hK)
    · exact hCm.2.2.subset (by rw [coe_erase]; exact Set.sdiff_subset)
  · intro C' hC'
    exact erase_insert (not_mem_of_admis_sdiff hI hC')
  · intro C hC
    rw [mem_filter] at hC
    exact insert_erase hC.2
  · intro C' _; rfl

/-- Sets through `x`. -/
def thru (J : Finset (Fin c)) (x : Fin c) : Finset (Finset (Fin c)) :=
  J.powerset.filter (fun I => x ∈ I ∧ 2 ≤ I.card)

lemma phi_rec (w : Finset (Fin c) → ℝ) (J : Finset (Fin c)) (x : Fin c) (hx : x ∈ J) :
    signedPartition w J = signedPartition w (J.erase x) +
      ∑ I ∈ thru J x, w I * signedPartition w (J \ I) := by
  rw [phi_def, phi_def, ← sum_filter_add_sum_filter_not (admis J) (fun C => ∃ I ∈ C, x ∈ I)]
  rw [add_comm]
  congr 1
  · apply sum_congr _ (fun _ _ => rfl)
    ext C
    rw [mem_filter, mem_admis, mem_admis]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨fun I hI => ?_, h2, h3⟩
      intro y hy
      rw [mem_erase]
      refine ⟨?_, h1 I hI hy⟩
      rintro rfl
      exact h4 ⟨I, hI, hy⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun I hI => (h1 I hI).trans (erase_subset _ _), h2, h3⟩, ?_⟩
      rintro ⟨I, hI, hxI⟩
      have := h1 I hI hxI
      simp at this
  · have hbu : (admis J).filter (fun C => ∃ I ∈ C, x ∈ I) =
        (thru J x).biUnion (fun I => (admis J).filter (fun C => I ∈ C)) := by
      ext C
      simp only [mem_filter, mem_biUnion, thru, mem_powerset]
      constructor
      · rintro ⟨hC, I, hI, hxI⟩
        have hCm := (mem_admis _ _).1 hC
        exact ⟨I, ⟨hCm.1 I hI, hxI, hCm.2.1 I hI⟩, hC, hI⟩
      · rintro ⟨I, ⟨_, hxI, _⟩, hC, hI⟩
        exact ⟨hC, I, hI, hxI⟩
    rw [hbu, sum_biUnion]
    · apply sum_congr rfl
      intro I hI
      simp only [thru, mem_filter, mem_powerset] at hI
      rw [sum_contains J I hI.1 hI.2.2, phi_def, mul_sum]
      apply sum_congr rfl
      intro C' hC'
      rw [prod_insert (not_mem_of_admis_sdiff hI.2.2 hC')]
    · intro I1 hI1 I2 hI2 hne
      simp only [coe_filter, thru, Set.mem_ofPred_eq, mem_powerset] at hI1 hI2
      rw [Function.onFun, disjoint_left]
      intro C hC1 hC2
      rw [mem_filter] at hC1 hC2
      have hCm := (mem_admis _ _).1 hC1.1
      have hd := hCm.2.2 hC1.2 hC2.2 hne
      exact disjoint_left.1 hd hI1.2.1 hI2.2.1

lemma phi_empty (w : Finset (Fin c) → ℝ) : signedPartition w ∅ = 1 := by
  rw [phi_def]
  have : admis (∅ : Finset (Fin c)) = {∅} := by
    ext C
    rw [mem_admis, mem_singleton]
    constructor
    · rintro ⟨h1, h2, _⟩
      rw [eq_empty_iff_forall_notMem]
      intro I hI
      have := h2 I hI
      rw [subset_empty.1 (h1 I hI)] at this
      simp at this
    · rintro rfl
      simp
  rw [this, sum_singleton, prod_empty]


/-- The inductive invariant. -/
def Good (w : Finset (Fin c) → ℝ) (J : Finset (Fin c)) : Prop :=
  0 < signedPartition w J ∧ ∀ x ∈ J,
    (3 / 4) * signedPartition w (J.erase x) ≤ signedPartition w J ∧
      signedPartition w J ≤ (5 / 4) * signedPartition w (J.erase x)

lemma tele (w : Finset (Fin c) → ℝ) (L : Finset (Fin c)) (hL : ∀ K ⊆ L, Good w K) :
    ∀ D ⊆ L, signedPartition w (L \ D) ≤ (4 / 3) ^ D.card * signedPartition w L := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | @insert y D' hy ih =>
    intro hsub
    have hD' : D' ⊆ L := (subset_insert _ _).trans hsub
    have hyL : y ∈ L \ D' := mem_sdiff.2 ⟨hsub (mem_insert_self _ _), hy⟩
    rw [sdiff_insert, card_insert_of_notMem hy, pow_succ]
    have hG := ((hL (L \ D') sdiff_subset).2 y hyL).1
    have h2 := ih hD'
    have hnn : 0 ≤ (4 / 3 : ℝ) ^ D'.card * signedPartition w L := by
      have := (hL L subset_rfl).1
      positivity
    nlinarith

lemma sdiff_eq_erase (J I : Finset (Fin c)) (x : Fin c) (hxI : x ∈ I) :
    J \ I = (J.erase x) \ (I.erase x) := by
  ext y
  by_cases hy : y = x
  · subst hy; simp [hxI]
  · simp [mem_sdiff, mem_erase, hy]

lemma all_good (w : Finset (Fin c) → ℝ)
    (hnum : ∀ J : Finset (Fin c), ∀ x ∈ J,
      ∑ I ∈ thru J x, |w I| * (4 / 3 : ℝ) ^ (I.card - 1) ≤ 1 / 4) :
    ∀ J, Good w J := by
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
  have hstep : ∀ x ∈ J, 0 < signedPartition w (J.erase x) ∧
      (3 / 4) * signedPartition w (J.erase x) ≤ signedPartition w J ∧
      signedPartition w J ≤ (5 / 4) * signedPartition w (J.erase x) := by
    intro x hx
    have hLsub : J.erase x ⊂ J := erase_ssubset hx
    have hL : ∀ K ⊆ J.erase x, Good w K := fun K hK => ih K (Finset.ssubset_of_subset_of_ssubset hK hLsub)
    have hpos := (hL _ subset_rfl).1
    have hterm : ∀ I ∈ thru J x, |w I * signedPartition w (J \ I)| ≤
        |w I| * (4 / 3 : ℝ) ^ (I.card - 1) * signedPartition w (J.erase x) := by
      intro I hI
      simp only [thru, mem_filter, mem_powerset] at hI
      have hD : I.erase x ⊆ J.erase x := erase_subset_erase x hI.1
      have heq := sdiff_eq_erase J I x hI.2.1
      have hb := tele w (J.erase x) hL (I.erase x) hD
      rw [← heq, card_erase_of_mem hI.2.1] at hb
      have hnn : 0 < signedPartition w (J \ I) := by
        rw [heq]; exact (hL _ sdiff_subset).1
      rw [abs_mul, abs_of_pos hnn, mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    have hsum : |∑ I ∈ thru J x, w I * signedPartition w (J \ I)| ≤
        (1 / 4) * signedPartition w (J.erase x) := by
      calc |∑ I ∈ thru J x, w I * signedPartition w (J \ I)|
          ≤ ∑ I ∈ thru J x, |w I * signedPartition w (J \ I)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ I ∈ thru J x, |w I| * (4 / 3 : ℝ) ^ (I.card - 1) * signedPartition w (J.erase x) :=
            sum_le_sum hterm
        _ = (∑ I ∈ thru J x, |w I| * (4 / 3 : ℝ) ^ (I.card - 1)) * signedPartition w (J.erase x) := by
            rw [sum_mul]
        _ ≤ (1 / 4) * signedPartition w (J.erase x) :=
            mul_le_mul_of_nonneg_right (hnum J x hx) hpos.le
    rw [phi_rec w J x hx]
    have := abs_le.1 hsum
    refine ⟨hpos, ?_, ?_⟩ <;> linarith [this.1, this.2]
  refine ⟨?_, fun x hx => (hstep x hx).2⟩
  rcases J.eq_empty_or_nonempty with hJ | ⟨x, hx⟩
  · rw [hJ, phi_empty]; norm_num
  · have := hstep x hx
    linarith [this.1, this.2.1]

lemma affine (w : Finset (Fin c) → ℝ) (J I : Finset (Fin c)) (hIJ : I ⊆ J) (hI : 2 ≤ I.card) :
    ∃ X : ℝ, ∀ t : ℝ, signedPartition (Function.update w I t) J = X + t * signedPartition w (J \ I) := by
  classical
  refine ⟨∑ C ∈ (admis J).filter (fun C => I ∉ C), ∏ K ∈ C, w K, fun t => ?_⟩
  rw [phi_def, ← sum_filter_add_sum_filter_not (admis J) (fun C => I ∈ C), add_comm]
  congr 1
  · apply sum_congr rfl
    intro C hC
    rw [mem_filter] at hC
    apply prod_congr rfl
    intro K hK
    have : K ≠ I := fun h => hC.2 (h ▸ hK)
    rw [Function.update_of_ne this]
  · rw [sum_contains J I hIJ hI, phi_def, mul_sum]
    apply sum_congr rfl
    intro C' hC'
    have hnot := not_mem_of_admis_sdiff hI hC'
    rw [prod_insert hnot, Function.update_self]
    congr 1
    apply prod_congr rfl
    intro K hK
    have : K ≠ I := fun h => hnot (h ▸ hK)
    rw [Function.update_of_ne this]

end SP

lemma numeric {c : ℕ} (S : ℝ) (N : ℕ) (hN : 0 < N)
    (hκ : (c : ℝ) * (S ^ 2 / N) ≤ 1 / (16 * Real.exp 1 ^ 2))
    (w : Finset (Fin c) → ℝ)
    (hw : ∀ I : Finset (Fin c), 2 ≤ I.card →
      |w I| ≤ (I.card : ℝ) ^ (I.card - 2) * (S ^ 2 / N) ^ (I.card - 1))
    (J : Finset (Fin c)) (x : Fin c) (hx : x ∈ J) :
    ∑ I ∈ thru J x, |w I| * (4 / 3 : ℝ) ^ (I.card - 1) ≤ 1 / 4 := by
  set p : ℝ := S ^ 2 / N with hpdef
  have hp : 0 ≤ p := by positivity
  set e : ℝ := Real.exp 1 with he
  have he2 : 2 ≤ e := by
    have := Real.add_one_le_exp 1; rw [he]; linarith
  set q : ℝ := e * (4 / 3 * ((c : ℝ) * p)) with hq
  have hq0 : 0 ≤ q := by positivity
  have heq : e * q ≤ 1 / 12 := by
    have h1 : e * q = e ^ 2 * (4 / 3) * ((c : ℝ) * p) := by rw [hq]; ring
    rw [h1]
    have he0 : 0 < e ^ 2 := by positivity
    calc e ^ 2 * (4 / 3) * ((c : ℝ) * p) ≤ e ^ 2 * (4 / 3) * (1 / (16 * e ^ 2)) :=
          mul_le_mul_of_nonneg_left hκ (by positivity)
      _ = 1 / 12 := by field_simp; ring
  have hq1 : q ≤ 1 / 24 := by
    by_contra h
    have h' := not_le.1 h
    nlinarith
  let f : ℕ → ℝ := fun n => if n = 0 then 0 else ((n : ℝ) + 1) ^ (n - 1) * p ^ n * (4 / 3) ^ n
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n; simp only [f]; split_ifs <;> positivity
  -- step 1
  have step1 : ∑ I ∈ thru J x, |w I| * (4 / 3 : ℝ) ^ (I.card - 1) ≤ ∑ I ∈ thru J x, f (I.card - 1) := by
    apply sum_le_sum
    intro I hI
    simp only [thru, mem_filter, mem_powerset] at hI
    obtain ⟨k, hk⟩ : ∃ k, I.card = k + 2 := ⟨I.card - 2, by omega⟩
    have hb := hw I hI.2.2
    rw [hk] at hb ⊢
    simp only [f, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
      show k + 1 - 1 = k by omega, Nat.add_one_ne_zero, if_false] at hb ⊢
    push_cast at hb ⊢
    have : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  -- step 2
  have step2 : ∑ I ∈ thru J x, f (I.card - 1) ≤ ∑ T ∈ (J.erase x).powerset, f T.card := by
    have hinj : Set.InjOn (fun I => I.erase x) (thru J x : Set (Finset (Fin c))) := by
      intro I1 h1 I2 h2 h
      simp only [thru, coe_filter, mem_powerset, Set.mem_ofPred_eq] at h1 h2
      have := congrArg (insert x) h
      simp only at this
      rwa [insert_erase h1.2.1, insert_erase h2.2.1] at this
    have heq : ∑ I ∈ thru J x, f (I.card - 1) = ∑ T ∈ (thru J x).image (fun I => I.erase x), f T.card := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro I hI
      simp only [thru, mem_filter, mem_powerset] at hI
      rw [card_erase_of_mem hI.2.1]
    rw [heq]
    apply sum_le_sum_of_subset_of_nonneg
    · intro T hT
      simp only [mem_image, thru, mem_filter, mem_powerset] at hT
      obtain ⟨I, hI, rfl⟩ := hT
      exact mem_powerset.2 (erase_subset_erase x hI.1)
    · intro T _ _; exact hf0 _
  -- step 3
  rw [sum_powerset_apply_card] at step2
  set M := (J.erase x).card with hM
  have hMc : M ≤ c := by
    have := card_le_univ (J.erase x); simpa using this
  -- step 4
  have step4 : ∀ n ∈ range (M + 1), (M.choose n) • f n ≤ if n = 0 then 0 else e * q ^ n := by
    intro n _
    rw [nsmul_eq_mul]
    by_cases hn : n = 0
    · simp [f, hn]
    · simp only [f, hn, if_false]
      have hch : (M.choose n : ℝ) ≤ (c : ℝ) ^ n / n.factorial := by
        calc (M.choose n : ℝ) ≤ (M : ℝ) ^ n / n.factorial := Nat.choose_le_pow_div n M
          _ ≤ (c : ℝ) ^ n / n.factorial := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hMc) n
      have hpow : ((n : ℝ) + 1) ^ (n - 1) ≤ ((n : ℝ) + 1) ^ n :=
        pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (Nat.sub_le n 1)
      have hexp : ((n : ℝ) + 1) ^ n / n.factorial ≤ e ^ (n + 1) := by
        have := Real.pow_div_factorial_le_exp (x := (n : ℝ) + 1) (by positivity) n
        rw [he, Real.exp_one_pow]; push_cast; exact this
      have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      calc (M.choose n : ℝ) * (((n : ℝ) + 1) ^ (n - 1) * p ^ n * (4 / 3) ^ n)
          ≤ ((c : ℝ) ^ n / n.factorial) * (((n : ℝ) + 1) ^ n * p ^ n * (4 / 3) ^ n) := by
            apply mul_le_mul hch _ (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (((n : ℝ) + 1) ^ n / n.factorial) * (4 / 3 * ((c : ℝ) * p)) ^ n := by
            field_simp; ring
        _ ≤ e ^ (n + 1) * (4 / 3 * ((c : ℝ) * p)) ^ n :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = e * q ^ n := by rw [hq]; ring
  have step5 : ∑ n ∈ range (M + 1), (if n = 0 then (0 : ℝ) else e * q ^ n) ≤ 1 / 4 := by
    rw [sum_range_succ']
    simp only [Nat.add_one_ne_zero, if_false, if_true, add_zero]
    have hg : ∑ i ∈ range M, q ^ i ≤ 1 / (1 - q) := by
      have := geom_sum_Ico_le_of_lt_one (m := 0) (n := M) hq0 (by linarith)
      rw [range_eq_Ico]; simpa using this
    have hsum : ∑ i ∈ range M, e * q ^ (i + 1) = e * q * ∑ i ∈ range M, q ^ i := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [hsum]
    have h1q : 0 < 1 - q := by linarith
    have heq0 : 0 ≤ e * q := by positivity
    calc e * q * ∑ i ∈ range M, q ^ i ≤ e * q * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hg heq0
      _ ≤ (1 / 12) * (24 / 23) := by
          apply mul_le_mul heq _ (by positivity) (by norm_num)
          rw [div_le_div_iff₀ h1q (by norm_num)]; linarith
      _ ≤ 1 / 4 := by norm_num
  calc ∑ I ∈ thru J x, |w I| * (4 / 3 : ℝ) ^ (I.card - 1) ≤ _ := step1
    _ ≤ _ := step2
    _ ≤ _ := sum_le_sum step4
    _ ≤ 1 / 4 := step5

theorem lemma_6_3' (c : ℕ) (S : ℝ) (N : ℕ) (hN : 0 < N)
    (hκ : (c : ℝ) * (S ^ 2 / N) ≤ 1 / (16 * Real.exp 1 ^ 2))
    (w : Finset (Fin c) → ℝ)
    (hw : ∀ I : Finset (Fin c), 2 ≤ I.card →
      |w I| ≤ (I.card : ℝ) ^ (I.card - 2) * (S ^ 2 / N) ^ (I.card - 1)) :
    (∀ J : Finset (Fin c), 0 < signedPartition w J) ∧
      (∀ J : Finset (Fin c), ∀ x ∈ J,
        |signedPartition w J / signedPartition w (J.erase x) - 1| ≤ 1 / 4) ∧
      (∀ I : Finset (Fin c), 2 ≤ I.card →
        HasDerivAt (fun t : ℝ => Real.log (signedPartition (Function.update w I t) Finset.univ))
            (signedPartition w (Finset.univ \ I) / signedPartition w Finset.univ) (w I) ∧
          0 < signedPartition w (Finset.univ \ I) / signedPartition w Finset.univ ∧
          signedPartition w (Finset.univ \ I) / signedPartition w Finset.univ ≤
            (2 : ℝ) ^ I.card) := by
  have hG := all_good w (fun J x hx => numeric S N hN hκ w hw J x hx)
  refine ⟨fun J => (hG J).1, ?_, ?_⟩
  · intro J x hx
    have h1 := (hG J).2 x hx
    have hpos := (hG (J.erase x)).1
    rw [abs_le]
    constructor
    · have : 3 / 4 ≤ signedPartition w J / signedPartition w (J.erase x) := by
        rw [le_div_iff₀ hpos]; linarith [h1.1]
      linarith
    · have : signedPartition w J / signedPartition w (J.erase x) ≤ 5 / 4 := by
        rw [div_le_iff₀ hpos]; linarith [h1.2]
      linarith
  · intro I hI
    obtain ⟨X, hX⟩ := affine w univ I (subset_univ I) hI
    set Y := signedPartition w (univ \ I)
    have hU : signedPartition w univ = X + w I * Y := by
      have := hX (w I); rwa [Function.update_eq_self] at this
    have hUpos := (hG univ).1
    have hYpos : 0 < Y := (hG _).1
    refine ⟨?_, div_pos hYpos hUpos, ?_⟩
    · have hfun : (fun t : ℝ => Real.log (signedPartition (Function.update w I t) univ)) =
          fun t => Real.log (X + t * Y) := by
        funext t; rw [hX]
      rw [hfun]
      have hlin : HasDerivAt (fun t : ℝ => X + t * Y) (1 * Y) (w I) :=
        ((hasDerivAt_id (w I)).mul_const Y).const_add X
      have := hlin.log (by rw [← hU]; exact hUpos.ne')
      rw [one_mul, ← hU] at this
      exact this
    · have ht := tele w univ (fun K _ => hG K) I (subset_univ I)
      rw [div_le_iff₀ hUpos]
      calc Y ≤ (4 / 3) ^ I.card * signedPartition w univ := ht
        _ ≤ 2 ^ I.card * signedPartition w univ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hUpos.le

end AcycTesting.NearLinear

open AcycTesting.NearLinear in
theorem solution (c : ℕ) (S : ℝ) (N : ℕ) (hN : 0 < N)
    (hκ : (c : ℝ) * (S ^ 2 / N) ≤ 1 / (16 * Real.exp 1 ^ 2))
    (w : Finset (Fin c) → ℝ)
    (hw : ∀ I : Finset (Fin c), 2 ≤ I.card →
      |w I| ≤ (I.card : ℝ) ^ (I.card - 2) * (S ^ 2 / N) ^ (I.card - 1)) :
    (∀ J : Finset (Fin c), 0 < signedPartition w J) ∧
      (∀ J : Finset (Fin c), ∀ x ∈ J,
        |signedPartition w J / signedPartition w (J.erase x) - 1| ≤ 1 / 4) ∧
      (∀ I : Finset (Fin c), 2 ≤ I.card →
        HasDerivAt (fun t : ℝ => Real.log (signedPartition (Function.update w I t) Finset.univ))
            (signedPartition w (Finset.univ \ I) / signedPartition w Finset.univ) (w I) ∧
          0 < signedPartition w (Finset.univ \ I) / signedPartition w Finset.univ ∧
          signedPartition w (Finset.univ \ I) / signedPartition w Finset.univ ≤
            (2 : ℝ) ^ I.card) :=
  lemma_6_3' c S N hN hκ w hw

#print axioms solution
