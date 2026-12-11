-- Prove2me | solution 1 for RobustLindbladLearn.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-11T06:00:12.37279+00:00
-- url     : https://prove2.me/submissions/86fb3991-f75d-4298-b21d-54a044983fe6

import Mathlib
import Definitions.hex_4e.hex_2c.Def_RobustLindbladLearn_Recovery

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

variable {n : ℕ}

/-- Restriction of a Pauli string to a set of sites. -/
def l33res (C : Pauli n) (T : Finset (Fin n)) : Pauli n := fun j => if j ∈ T then C j else 0

theorem l33_mem_supp (P : Pauli n) (j : Fin n) : j ∈ support P ↔ P j ≠ 0 := by
  simp [support]

theorem l33_addP_assoc (P A B : Pauli n) : addP (addP P A) B = addP P (addP A B) := by
  funext j; simp only [addP]; split_ifs <;> simp_all

theorem l33_supp_addP (P A : Pauli n) : support (addP P A) = support P ∪ support A := by
  ext j; simp only [l33_mem_supp, Finset.mem_union, addP]; split_ifs <;> simp_all

theorem l33_suppPair_addP (P Q A : Pauli n) :
    suppPair (addP P A) (addP Q A) = suppPair P Q ∪ support A := by
  ext j; simp only [suppPair, l33_supp_addP, Finset.mem_union]; tauto

theorem l33_supp_res (C : Pauli n) (T : Finset (Fin n)) : support (l33res C T) = support C ∩ T := by
  ext j; simp only [l33_mem_supp, Finset.mem_inter, l33res]; split_ifs <;> simp_all

theorem l33_addP_res (C : Pauli n) (T : Finset (Fin n)) :
    addP (l33res C T) (l33res C (support C \ T)) = C := by
  funext j; simp only [addP, l33res, Finset.mem_sdiff, l33_mem_supp]; split_ifs <;> simp_all

theorem l33_res_left (A B : Pauli n) (h : Disjoint (support B) (support A)) :
    l33res (addP A B) (support A) = A := by
  funext j
  have : j ∈ support B → j ∉ support A := fun hb => Finset.disjoint_left.mp h hb
  simp only [l33res, addP, l33_mem_supp] at this ⊢; split_ifs <;> simp_all

theorem l33_res_right (A B : Pauli n) (h : Disjoint (support B) (support A)) :
    l33res (addP A B) (support (addP A B) \ support A) = B := by
  funext j
  have : j ∈ support B → j ∉ support A := fun hb => Finset.disjoint_left.mp h hb
  simp only [l33res, addP, l33_supp_addP, Finset.mem_sdiff, Finset.mem_union, l33_mem_supp] at this ⊢
  split_ifs <;> simp_all

theorem l33_addP_zero (P : Pauli n) : addP P 0 = P := by
  funext j; simp [addP]

theorem l33_mem_ext0 (k : ℕ) (P Q A : Pauli n) :
    A ∈ extSet0 k P Q ↔ Disjoint (support A) (suppPair P Q) ∧ (suppPair P Q ∪ support A).card ≤ k := by
  simp [extSet0]

theorem l33_dbl (k : ℕ) (P Q : Pauli n) (F : Pauli n → Pauli n → ℂ) :
    ∑ A ∈ extSet0 k P Q, ∑ B ∈ extSet0 k (addP P A) (addP Q A), F A B =
      ∑ C ∈ extSet0 k P Q, ∑ T ∈ (support C).powerset,
        F (l33res C T) (l33res C (support C \ T)) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨addP x.1 x.2, support x.1⟩)
    (fun y _ => ⟨l33res y.1 y.2, l33res y.1 (support y.1 \ y.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ hx
    simp only [Finset.mem_sigma, l33_mem_ext0, l33_suppPair_addP] at hx
    obtain ⟨⟨hA1, hA2⟩, hB1, hB2⟩ := hx
    simp only [Finset.mem_sigma, l33_mem_ext0, Finset.mem_powerset, l33_supp_addP]
    refine ⟨⟨Finset.disjoint_union_left.mpr ⟨hA1, Finset.disjoint_union_right.mp hB1 |>.1⟩, ?_⟩,
      Finset.subset_union_left⟩
    rwa [← Finset.union_assoc]
  · rintro ⟨C, T⟩ hy
    simp only [Finset.mem_sigma, l33_mem_ext0, Finset.mem_powerset] at hy
    obtain ⟨⟨hC1, hC2⟩, hT⟩ := hy
    simp only [Finset.mem_sigma, l33_mem_ext0, l33_suppPair_addP, l33_supp_res]
    refine ⟨⟨Finset.disjoint_of_subset_left Finset.inter_subset_left hC1,
      le_trans (Finset.card_le_card (Finset.union_subset_union_right Finset.inter_subset_left)) hC2⟩,
      ?_, le_trans (Finset.card_le_card ?_) hC2⟩
    · rw [Finset.disjoint_left]
      intro j hj
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hj ⊢
      rintro (h | h)
      · exact Finset.disjoint_left.mp hC1 hj.1 h
      · exact hj.2.2 h.2
    · intro j
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
  · rintro ⟨A, B⟩ hx
    simp only [Finset.mem_sigma, l33_mem_ext0, l33_suppPair_addP] at hx
    have hd : Disjoint (support B) (support A) := Finset.disjoint_union_right.mp hx.2.1 |>.2
    simp only [l33_res_left A B hd, l33_res_right A B hd]
  · rintro ⟨C, T⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hy
    simp only [l33_addP_res, l33_supp_res, Finset.inter_eq_right.mpr hy.2]
  · rintro ⟨A, B⟩ hx
    simp only [Finset.mem_sigma, l33_mem_ext0, l33_suppPair_addP] at hx
    have hd : Disjoint (support B) (support A) := Finset.disjoint_union_right.mp hx.2.1 |>.2
    simp only [l33_res_left A B hd, l33_res_right A B hd]

theorem l33_sign (X : Finset (Fin n)) :
    ∑ T ∈ X.powerset, (-1 : ℂ) ^ T.card = if X = ∅ then 1 else 0 := by
  have h := Finset.sum_powerset_neg_one_pow_card (x := X)
  have h' := congrArg (Int.cast : ℤ → ℂ) h
  push_cast at h'
  exact h'

theorem l33_sign' (X : Finset (Fin n)) :
    ∑ T ∈ X.powerset, (-1 : ℂ) ^ (X \ T).card = if X = ∅ then 1 else 0 := by
  have e : ∀ T ∈ X.powerset, (-1 : ℂ) ^ (X \ T).card = (-1) ^ X.card * (-1) ^ T.card := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    rw [Finset.card_sdiff_of_subset hT]
    have hle : T.card ≤ X.card := Finset.card_le_card hT
    rw [show (-1 : ℂ) ^ X.card = (-1) ^ (X.card - T.card) * (-1) ^ T.card by
      rw [← pow_add, Nat.sub_add_cancel hle]]
    rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, l33_sign]
  split_ifs with hX <;> simp [hX]

theorem l33_supp_eq_empty (C : Pauli n) : support C = ∅ ↔ C = 0 := by
  constructor
  · intro h; funext j
    by_contra hc
    have : j ∈ support C := (l33_mem_supp C j).mpr hc
    simp [h] at this
  · rintro rfl; ext j; simp [l33_mem_supp]

theorem l33_collapse (k : ℕ) (P Q : Pauli n) (hk : (suppPair P Q).card ≤ k) (g : Pauli n → ℂ) :
    ∑ C ∈ extSet0 k P Q, (if support C = ∅ then 1 else 0) * g C = g 0 := by
  rw [Finset.sum_eq_single 0]
  · simp [(l33_supp_eq_empty 0).mpr rfl]
  · intro C _ hC
    rw [if_neg (fun h => hC ((l33_supp_eq_empty C).mp h))]; simp
  · intro h; exfalso; apply h
    rw [l33_mem_ext0, (l33_supp_eq_empty 0).mpr rfl]
    simpa using hk

theorem l33_inv1 (k : ℕ) (y : Arr n) (P Q : Pauli n) (hk : (suppPair P Q).card ≤ k) :
    Zmap k (Zinv k y) P Q = y P Q := by
  simp only [Zmap, Zinv, l33_addP_assoc]
  rw [l33_dbl k P Q (fun A B => (-1 : ℂ) ^ weight B * y (addP P (addP A B)) (addP Q (addP A B)))]
  simp only [l33_addP_res, weight, l33_supp_res, ← Finset.sum_mul,
    Finset.inter_eq_right.mpr Finset.sdiff_subset, l33_sign']
  rw [l33_collapse k P Q hk (fun C => y (addP P C) (addP Q C))]
  simp only [l33_addP_zero]

theorem l33_inv2 (k : ℕ) (y : Arr n) (P Q : Pauli n) (hk : (suppPair P Q).card ≤ k) :
    Zinv k (Zmap k y) P Q = y P Q := by
  simp only [Zmap, Zinv, Finset.mul_sum, l33_addP_assoc]
  rw [l33_dbl k P Q (fun A B => (-1 : ℂ) ^ weight A * y (addP P (addP A B)) (addP Q (addP A B)))]
  simp only [l33_addP_res, weight, l33_supp_res, ← Finset.sum_mul]
  have e : ∀ C : Pauli n, ∑ T ∈ (support C).powerset, (-1 : ℂ) ^ (support C ∩ T).card =
      if support C = ∅ then 1 else 0 := by
    intro C
    rw [← l33_sign (support C)]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hT)]
  simp only [e]
  rw [l33_collapse k P Q hk (fun C => y (addP P C) (addP Q C))]
  simp only [l33_addP_zero]

theorem l33_addP_out (P Q A : Pauli n) (i : Fin n) (hi : i ∉ suppPair P Q) : addP P A i = A i := by
  have : P i = 0 := by
    by_contra h; exact hi (Finset.mem_union_left _ ((l33_mem_supp P i).mpr h))
  simp only [addP]; split_ifs with h <;> simp [h, this]

theorem l33_addP_out' (P Q A : Pauli n) (i : Fin n) (hi : i ∉ suppPair P Q) : addP Q A i = A i := by
  have : Q i = 0 := by
    by_contra h; exact hi (Finset.mem_union_right _ ((l33_mem_supp Q i).mpr h))
  simp only [addP]; split_ifs with h <;> simp [h, this]

theorem l33_ext_zero (k : ℕ) (P Q A : Pauli n) (hA : A ∈ extSet0 k P Q) (i : Fin n)
    (hi : i ∈ suppPair P Q) : A i = 0 := by
  rw [l33_mem_ext0] at hA
  by_contra h
  exact Finset.disjoint_left.mp hA.1 ((l33_mem_supp A i).mpr h) hi

theorem l33_addP_in (k : ℕ) (P Q A : Pauli n) (hA : A ∈ extSet0 k P Q) (R : Pauli n) (i : Fin n)
    (hi : i ∈ suppPair P Q) : addP R A i = R i := by
  simp [addP, l33_ext_zero k P Q A hA i hi]

/-- The core counting bound: each `w ∈ I°_k` is hit by at most `2^{|S_w|} ≤ 2^k` pairs `(v, A)`. -/
theorem l33_count (k : ℕ) (z : Arr n) (j : Fin n) :
    ∑ v ∈ (Iok n k).filter (fun v => j ∈ suppPair v.1 v.2),
      ∑ A ∈ extSet0 k v.1 v.2, ‖z (addP v.1 A) (addP v.2 A)‖ ≤
    2 ^ k * ∑ v ∈ (Iok n k).filter (fun v => j ∈ suppPair v.1 v.2), ‖z v.1 v.2‖ := by
  set F := (Iok n k).filter (fun v => j ∈ suppPair v.1 v.2) with hF
  rw [Finset.sum_sigma']
  set ψ : (Σ _ : Pauli n × Pauli n, Pauli n) → (Σ _ : Pauli n × Pauli n, Finset (Fin n)) :=
    fun x => ⟨(addP x.1.1 x.2, addP x.1.2 x.2), suppPair x.1.1 x.1.2⟩ with hψ
  have hinj : Set.InjOn ψ (F.sigma fun v => extSet0 k v.1 v.2) := by
    rintro ⟨⟨P, Q⟩, A⟩ hx ⟨⟨P', Q'⟩, A'⟩ hx' he
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hx hx'
    simp only [hψ, Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at he
    obtain ⟨⟨h1, h2⟩, hS⟩ := he
    have hPA := fun i => congrFun h1 i
    have hQA := fun i => congrFun h2 i
    have key : ∀ i, P i = P' i ∧ Q i = Q' i ∧ A i = A' i := by
      intro i
      by_cases hi : i ∈ suppPair P Q
      · have hi' : i ∈ suppPair P' Q' := hS ▸ hi
        have a1 := l33_addP_in k P Q A hx.2 P i hi
        have a2 := l33_addP_in k P Q A hx.2 Q i hi
        have a3 := l33_addP_in k P' Q' A' hx'.2 P' i hi'
        have a4 := l33_addP_in k P' Q' A' hx'.2 Q' i hi'
        refine ⟨?_, ?_, ?_⟩
        · rw [← a1, ← a3]; exact hPA i
        · rw [← a2, ← a4]; exact hQA i
        · rw [l33_ext_zero k P Q A hx.2 i hi, l33_ext_zero k P' Q' A' hx'.2 i hi']
      · have hi' : i ∉ suppPair P' Q' := hS ▸ hi
        have hP : P i = 0 := by
          by_contra h; exact hi (Finset.mem_union_left _ ((l33_mem_supp P i).mpr h))
        have hQ : Q i = 0 := by
          by_contra h; exact hi (Finset.mem_union_right _ ((l33_mem_supp Q i).mpr h))
        have hP' : P' i = 0 := by
          by_contra h; exact hi' (Finset.mem_union_left _ ((l33_mem_supp P' i).mpr h))
        have hQ' : Q' i = 0 := by
          by_contra h; exact hi' (Finset.mem_union_right _ ((l33_mem_supp Q' i).mpr h))
        refine ⟨hP.trans hP'.symm, hQ.trans hQ'.symm, ?_⟩
        have := hPA i
        rwa [l33_addP_out P Q A i hi, l33_addP_out P' Q' A' i hi'] at this
    have eP : P = P' := funext fun i => (key i).1
    have eQ : Q = Q' := funext fun i => (key i).2.1
    have eA : A = A' := funext fun i => (key i).2.2
    subst eP eQ eA; rfl
  have hmaps : ∀ x ∈ F.sigma (fun v => extSet0 k v.1 v.2),
      ψ x ∈ F.sigma (fun w => (suppPair w.1 w.2).powerset) := by
    rintro ⟨⟨P, Q⟩, A⟩ hx
    simp only [Finset.mem_sigma, hF, Finset.mem_filter] at hx
    obtain ⟨⟨hI, hj⟩, hA⟩ := hx
    have hA' := (l33_mem_ext0 k P Q A).mp hA
    simp only [hψ, Finset.mem_sigma, hF, Finset.mem_filter, Finset.mem_powerset, l33_suppPair_addP]
    refine ⟨⟨?_, Finset.mem_union_left _ hj⟩, Finset.subset_union_left⟩
    simp only [Iok, Finset.mem_filter, Finset.mem_univ, true_and, l33_suppPair_addP] at hI ⊢
    refine ⟨?_, hA'.2⟩
    intro h0
    apply hI.1
    simp only [Prod.mk.injEq] at h0 ⊢
    constructor
    · funext i
      by_cases hi : i ∈ suppPair P Q
      · rw [← l33_addP_in k P Q A hA P i hi]; exact congrFun h0.1 i
      · by_contra h; exact hi (Finset.mem_union_left _ ((l33_mem_supp P i).mpr h))
    · funext i
      by_cases hi : i ∈ suppPair P Q
      · rw [← l33_addP_in k P Q A hA Q i hi]; exact congrFun h0.2 i
      · by_contra h; exact hi (Finset.mem_union_right _ ((l33_mem_supp Q i).mpr h))
  calc ∑ x ∈ F.sigma (fun v => extSet0 k v.1 v.2), ‖z (addP x.1.1 x.2) (addP x.1.2 x.2)‖
      = ∑ y ∈ (F.sigma fun v => extSet0 k v.1 v.2).image ψ, ‖z y.1.1 y.1.2‖ := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ y ∈ F.sigma (fun w => (suppPair w.1 w.2).powerset), ‖z y.1.1 y.1.2‖ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact hmaps x hx
        · intros; exact norm_nonneg _
    _ = ∑ w ∈ F, (2 : ℝ) ^ (suppPair w.1 w.2).card * ‖z w.1 w.2‖ := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ w ∈ F, (2 : ℝ) ^ k * ‖z w.1 w.2‖ := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hw' : (suppPair w.1 w.2).card ≤ k := by
          simp only [hF, Iok, Finset.mem_filter, Finset.mem_univ, true_and] at hw; exact hw.1.2
        gcongr
        norm_num
    _ = 2 ^ k * ∑ w ∈ F, ‖z w.1 w.2‖ := by rw [Finset.mul_sum]

theorem l33_sup (k : ℕ) (f g : Fin n → ℝ) (h : ∀ j, f j ≤ 2 ^ k * g j) :
    (⨆ j, f j) ≤ 2 ^ k * ⨆ j, g j := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simp [Real.iSup_of_isEmpty]
  · refine ciSup_le fun j => (h j).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_ciSup (Set.finite_range g).bddAbove j

theorem l33_norm (k : ℕ) (z w : Arr n)
    (hw : ∀ P Q, ‖w P Q‖ ≤ ∑ A ∈ extSet0 k P Q, ‖z (addP P A) (addP Q A)‖) :
    locNormChi k w ≤ 2 ^ k * locNormChi k z := by
  have hj : ∀ j : Fin n, ∑ v ∈ (Iok n k).filter (fun v => j ∈ suppPair v.1 v.2), ‖w v.1 v.2‖ ≤
      2 ^ k * ∑ v ∈ (Iok n k).filter (fun v => j ∈ suppPair v.1 v.2), ‖z v.1 v.2‖ :=
    fun j => (Finset.sum_le_sum fun v _ => hw v.1 v.2).trans (l33_count k z j)
  unfold locNormChi
  exact l33_sup k _ _ hj

end RobustLindbladLearn

open RobustLindbladLearn LindbladTolerant.Testing in
theorem solution (n k : ℕ) :
    (∀ (y : Arr n), ∀ v ∈ Iok n k,
      Zmap k (Zinv k y) v.1 v.2 = y v.1 v.2 ∧ Zinv k (Zmap k y) v.1 v.2 = y v.1 v.2) ∧
    ∀ z : Arr n, locNormChi k (Zmap k z) ≤ 2 ^ k * locNormChi k z ∧
      locNormChi k (Zinv k z) ≤ 2 ^ k * locNormChi k z := by
  refine ⟨fun y v hv => ?_, fun z => ⟨?_, ?_⟩⟩
  · have hk : (suppPair v.1 v.2).card ≤ k := by
      simp only [Iok, Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv.2
    exact ⟨l33_inv1 k y v.1 v.2 hk, l33_inv2 k y v.1 v.2 hk⟩
  · exact l33_norm k z _ fun P Q => norm_sum_le _ _
  · refine l33_norm k z _ fun P Q => (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun A _ => ?_
    simp [norm_pow]
