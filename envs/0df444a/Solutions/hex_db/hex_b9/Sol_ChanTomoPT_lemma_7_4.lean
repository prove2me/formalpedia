-- Prove2me | solution 1 for ChanTomoPT.lemma_7_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:29:02.254494+00:00
-- url     : https://prove2.me/submissions/525bd639-54b8-4bb5-84b1-5f872352824e

import Mathlib
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation

open Matrix MeasureTheory
open scoped ComplexOrder

namespace L74

/-- invariance of a 4-index array under conjugation by `V ⊗ V` -/
def InvUnder {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → ι → ι → ι → ℂ) (V : Matrix ι ι ℂ) :
    Prop :=
  ∀ i j k l, M i j k l = ∑ p, ∑ r, ∑ q, ∑ s,
    (V i p * star (V k r)) * (V j q * star (V l s)) * M p q r s

/-- monomial matrix `V i p = [p = π i] c i` -/
def monoM {ι : Type} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι) (c : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i p => if p = π i then c i else 0

lemma monoM_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι) (c : ι → ℂ)
    (hc : ∀ i, star (c i) * c i = 1) :
    monoM π c ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  simp only [monoM, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_single (π.symm a)]
  · simp only [Equiv.apply_symm_apply, if_true]
    by_cases hab : a = b
    · subst hab; simpa using hc (π.symm a)
    · have h2 : ¬ (b = a) := fun h => hab h.symm
      simp [hab, h2]
  · intro m hm
    have h3 : ¬ (a = π m) := by
      intro h; apply hm; rw [h, Equiv.symm_apply_apply]
    simp [h3]

lemma inv_mono {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → ι → ι → ι → ℂ) (π : Equiv.Perm ι)
    (c : ι → ℂ) (h : InvUnder M (monoM π c)) (i j k l : ι) :
    M i j k l = c i * star (c k) * (c j * star (c l)) * M (π i) (π j) (π k) (π l) := by
  rw [h i j k l]
  simp only [monoM, Matrix.of_apply]
  rw [Fintype.sum_eq_single (π i) (fun p hp => by simp [hp])]
  rw [Fintype.sum_eq_single (π k) (fun r hr => by simp [hr])]
  rw [Fintype.sum_eq_single (π j) (fun q hq => by simp [hq])]
  rw [Fintype.sum_eq_single (π l) (fun s hs => by simp [hs])]
  simp

/-- the phase vector with `I` at `a` -/
def ph {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) : ι → ℂ := fun x => if x = a then Complex.I else 1

lemma ph_unit {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) (x : ι) : star (ph a x) * ph a x = 1 := by
  unfold ph
  split_ifs
  · simp [Complex.ext_iff]
  · simp

lemma vanish {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → ι → ι → ι → ℂ)
    (h : ∀ V ∈ Matrix.unitaryGroup ι ℂ, InvUnder M V) (i j k l : ι)
    (hn : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) : M i j k l = 0 := by
  have key : ∀ a : ι, M i j k l =
      ph a i * star (ph a k) * (ph a j * star (ph a l)) * M i j k l := by
    intro a
    have := inv_mono M (Equiv.refl _) (ph a) (h _ (monoM_unitary _ _ (ph_unit a))) i j k l
    simpa using this
  have hI : (1 - Complex.I) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  by_cases hik : i = k
  · -- then j ≠ l
    have hjl : j ≠ l := fun e => hn (Or.inl ⟨hik, e⟩)
    have e := key j
    subst hik
    have hlj : l ≠ j := fun e => hjl e.symm
    by_cases hij : i = j
    · subst hij
      simp [ph, hlj] at e
      -- e : M = I * star I * I * M or similar
      have e2 : (1 - Complex.I) * M i i i l = 0 := by
        linear_combination e
      rcases mul_eq_zero.mp e2 with h1 | h1
      · exact absurd h1 hI
      · exact h1
    · simp [ph, hij, hlj] at e
      have e2 : (1 - Complex.I) * M i j i l = 0 := by
        linear_combination e
      rcases mul_eq_zero.mp e2 with h1 | h1
      · exact absurd h1 hI
      · exact h1
  · by_cases hil : i = l
    · have hjk : j ≠ k := fun e => hn (Or.inr ⟨hil, e⟩)
      have e := key j
      subst hil
      have hkj : k ≠ j := fun e => hjk e.symm
      by_cases hij : i = j
      · subst hij
        simp [ph, hkj] at e
        have e2 : (1 - Complex.I) * M i i k i = 0 := by
          linear_combination e
        rcases mul_eq_zero.mp e2 with h1 | h1
        · exact absurd h1 hI
        · exact h1
      · simp [ph, hij, hkj] at e
        have e2 : (1 - Complex.I) * M i j k i = 0 := by
          linear_combination e
        rcases mul_eq_zero.mp e2 with h1 | h1
        · exact absurd h1 hI
        · exact h1
    · have e := key i
      have hki : k ≠ i := fun e => hik e.symm
      have hli : l ≠ i := fun e => hil e.symm
      by_cases hji : j = i
      · subst hji
        simp [ph, hki, hli] at e
        have e2 : (2 : ℂ) * M j j k l = 0 := by
          linear_combination e
        rcases mul_eq_zero.mp e2 with h1 | h1
        · norm_num at h1
        · exact h1
      · simp [ph, hki, hli, hji] at e
        have e2 : (1 - Complex.I) * M i j k l = 0 := by
          linear_combination e
        rcases mul_eq_zero.mp e2 with h1 | h1
        · exact absurd h1 hI
        · exact h1

lemma perm_inv {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → ι → ι → ι → ℂ)
    (h : ∀ V ∈ Matrix.unitaryGroup ι ℂ, InvUnder M V) (π : Equiv.Perm ι)
    (i j k l : ι) : M i j k l = M (π i) (π j) (π k) (π l) := by
  have := inv_mono M π (fun _ => 1)
    (h _ (monoM_unitary _ _ (fun _ => by simp))) i j k l
  simpa using this

/-! ### A Householder reflection with two nonzero entries in its first row -/

/-- Householder vector `(3/5, 4/5, 0, …)` -/
noncomputable def hv {ι : Type} [Fintype ι] [DecidableEq ι] (i0 i1 : ι) : ι → ℂ :=
  fun p => if p = i0 then 3 / 5 else if p = i1 then 4 / 5 else 0

noncomputable def hP {ι : Type} [Fintype ι] [DecidableEq ι] (i0 i1 : ι) : Matrix ι ι ℂ :=
  Matrix.of fun a b => hv i0 i1 a * star (hv i0 i1 b)

noncomputable def hH {ι : Type} [Fintype ι] [DecidableEq ι] (i0 i1 : ι) : Matrix ι ι ℂ :=
  1 - (2 : ℂ) • hP i0 i1

lemma hv_star {ι : Type} [Fintype ι] [DecidableEq ι] (i0 i1 : ι) (p : ι) : star (hv i0 i1 p) = hv i0 i1 p := by
  unfold hv
  split_ifs
  · simp [Complex.ext_iff]
  · simp [Complex.ext_iff]
  · simp

lemma hv_norm {ι : Type} [Fintype ι] [DecidableEq ι] (i0 i1 : ι) (h01 : i0 ≠ i1) :
    ∑ m, star (hv i0 i1 m) * hv i0 i1 m = 1 := by
  rw [Fintype.sum_eq_add i0 i1 h01]
  · simp only [hv_star]
    simp only [hv, if_true, if_neg h01.symm]
    norm_num
  · intro x hx
    simp [hv, hx.1, hx.2]

lemma hP_star {ι : Type} [Fintype ι] [DecidableEq ι] (i0 i1 : ι) : star (hP i0 i1) = hP i0 i1 := by
  ext a b
  simp only [hP, Matrix.star_apply, Matrix.of_apply, star_mul', star_star, hv_star]
  ring

lemma hP_sq {ι : Type} [Fintype ι] [DecidableEq ι] (i0 i1 : ι) (h01 : i0 ≠ i1) : hP i0 i1 * hP i0 i1 = hP i0 i1 := by
  ext a b
  simp only [hP, Matrix.mul_apply, Matrix.of_apply]
  have hn := hv_norm i0 i1 h01
  calc ∑ m, hv i0 i1 a * star (hv i0 i1 m) * (hv i0 i1 m * star (hv i0 i1 b))
      = hv i0 i1 a * star (hv i0 i1 b) * ∑ m, star (hv i0 i1 m) * hv i0 i1 m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        ring
    _ = hv i0 i1 a * star (hv i0 i1 b) := by rw [hn, mul_one]

lemma hH_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (i0 i1 : ι) (h01 : i0 ≠ i1) :
    hH i0 i1 ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hs : star (hH i0 i1) = hH i0 i1 := by
    simp only [hH, star_sub, star_one, star_smul, hP_star]
    simp
  rw [hs]
  unfold hH
  have hsq := hP_sq i0 i1 h01
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hsq]
  module

lemma hH_row {ι : Type} [Fintype ι] [DecidableEq ι] (i0 i1 : ι) (h01 : i0 ≠ i1) :
    hH i0 i1 i0 i0 = 7 / 25 ∧ hH i0 i1 i0 i1 = -24 / 25 ∧
      ∀ p, p ≠ i0 → p ≠ i1 → hH i0 i1 i0 p = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [hH, hP, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      hv_star]
    simp only [hv, if_true]
    norm_num
  · simp only [hH, hP, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      hv_star]
    simp only [hv, if_true, if_neg h01, if_neg h01.symm]
    norm_num
  · intro p hp0 hp1
    simp only [hH, hP, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      hv_star]
    simp [hv, hp0, hp1, Ne.symm hp0]

lemma sum4 {ι : Type} [Fintype ι] [DecidableEq ι] (i0 i1 : ι) (g : ι → ℂ)
    (hg : ∀ x, x ≠ i0 → x ≠ i1 → g x = 0) (M : ι → ι → ι → ι → ℂ) :
    ∑ p, ∑ r, ∑ q, ∑ s, (g p * star (g r)) * (g q * star (g s)) * M p q r s =
      ∑ p ∈ ({i0, i1} : Finset ι), ∑ r ∈ ({i0, i1} : Finset ι),
        ∑ q ∈ ({i0, i1} : Finset ι), ∑ s ∈ ({i0, i1} : Finset ι),
          (g p * star (g r)) * (g q * star (g s)) * M p q r s := by
  have L : ∀ (f : ι → ℂ), (∀ x, x ≠ i0 → x ≠ i1 → f x = 0) →
      ∑ x, f x = ∑ x ∈ ({i0, i1} : Finset ι), f x := by
    intro f hf
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hf x hx.1 hx.2
  calc ∑ p, ∑ r, ∑ q, ∑ s, (g p * star (g r)) * (g q * star (g s)) * M p q r s
      = ∑ p ∈ ({i0, i1} : Finset ι), ∑ r, ∑ q, ∑ s,
          (g p * star (g r)) * (g q * star (g s)) * M p q r s :=
        L _ (fun p hp0 hp1 => by simp [hg p hp0 hp1])
    _ = ∑ p ∈ ({i0, i1} : Finset ι), ∑ r ∈ ({i0, i1} : Finset ι), ∑ q, ∑ s,
          (g p * star (g r)) * (g q * star (g s)) * M p q r s :=
        Finset.sum_congr rfl (fun p _ => L _ (fun r hr0 hr1 => by simp [hg r hr0 hr1]))
    _ = ∑ p ∈ ({i0, i1} : Finset ι), ∑ r ∈ ({i0, i1} : Finset ι),
          ∑ q ∈ ({i0, i1} : Finset ι), ∑ s,
          (g p * star (g r)) * (g q * star (g s)) * M p q r s :=
        Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ =>
          L _ (fun q hq0 hq1 => by simp [hg q hq0 hq1])))
    _ = _ :=
        Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ =>
          Finset.sum_congr rfl (fun q _ => L _ (fun s hs0 hs1 => by simp [hg s hs0 hs1]))))

/-! ### The commutant of `{V ⊗ V}`: invariant arrays are combinations of `1` and the swap -/

theorem structure_thm {ι : Type} [Fintype ι] [DecidableEq ι] (i0 i1 : ι) (h01 : i0 ≠ i1)
    (M : ι → ι → ι → ι → ℂ)
    (h : ∀ V ∈ Matrix.unitaryGroup ι ℂ, InvUnder M V) :
    ∃ α β : ℂ, ∀ i j k l, M i j k l =
      α * (if i = k ∧ j = l then 1 else 0) + β * (if i = l ∧ j = k then 1 else 0) := by
  have trans2 : ∀ i j : ι, i ≠ j → ∃ π : Equiv.Perm ι, π i = i0 ∧ π j = i1 := by
    intro i j hij
    let τ1 : Equiv.Perm ι := Equiv.swap i0 i
    let σ : Equiv.Perm ι := (Equiv.swap (τ1 i1) j) * τ1
    have hτ0 : τ1 i0 = i := Equiv.swap_apply_left _ _
    have hσ0 : σ i0 = i := by
      show Equiv.swap (τ1 i1) j (τ1 i0) = i
      rw [hτ0]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro e
        apply h01
        apply τ1.injective
        rw [hτ0]
        exact e
      · exact hij
    have hσ1 : σ i1 = j := by
      show Equiv.swap (τ1 i1) j (τ1 i1) = j
      exact Equiv.swap_apply_left _ _
    refine ⟨σ.symm, ?_, ?_⟩
    · rw [← hσ0]; simp
    · rw [← hσ1]; simp
  have hA : ∀ i j, i ≠ j → M i j i j = M i0 i1 i0 i1 := by
    intro i j hij
    obtain ⟨π, h1, h2⟩ := trans2 i j hij
    rw [perm_inv M h π, h1, h2]
  have hB : ∀ i j, i ≠ j → M i j j i = M i0 i1 i1 i0 := by
    intro i j hij
    obtain ⟨π, h1, h2⟩ := trans2 i j hij
    rw [perm_inv M h π, h1, h2]
  have hG : ∀ i, M i i i i = M i0 i0 i0 i0 := by
    intro i
    rw [perm_inv M h (Equiv.swap i i0)]
    simp
  have z : ∀ p q r s, ¬ ((p = r ∧ q = s) ∨ (p = s ∧ q = r)) → M p q r s = 0 :=
    fun p q r s hn => vanish M h p q r s hn
  have h10 : i1 ≠ i0 := fun e => h01 e.symm
  obtain ⟨ha, hb, hz⟩ := hH_row i0 i1 h01
  have hγ : M i0 i0 i0 i0 = M i0 i1 i0 i1 + M i0 i1 i1 i0 := by
    have e := h _ (hH_unitary i0 i1 h01) i0 i0 i0 i0
    rw [sum4 i0 i1 (hH i0 i1 i0) hz M] at e
    simp only [Finset.sum_pair h01] at e
    rw [hG i1, hA i1 i0 h10, hB i1 i0 h10] at e
    rw [z i0 i0 i0 i1 (by simp [h01, h10]), z i0 i0 i1 i0 (by simp [h01, h10]),
      z i0 i1 i0 i0 (by simp [h01, h10]), z i1 i0 i0 i0 (by simp [h01, h10]),
      z i0 i0 i1 i1 (by simp [h01, h10]), z i1 i1 i0 i0 (by simp [h01, h10]),
      z i0 i1 i1 i1 (by simp [h01, h10]), z i1 i0 i1 i1 (by simp [h01, h10]),
      z i1 i1 i0 i1 (by simp [h01, h10]), z i1 i1 i1 i0 (by simp [h01, h10])] at e
    rw [ha, hb] at e
    have s1 : star (7 / 25 : ℂ) = 7 / 25 := by
      have h7 : (7 / 25 : ℂ) = ((7 / 25 : ℝ) : ℂ) := by push_cast; ring
      rw [h7, Complex.star_def, Complex.conj_ofReal]
    have s2 : star (-24 / 25 : ℂ) = -24 / 25 := by
      have h7 : (-24 / 25 : ℂ) = ((-24 / 25 : ℝ) : ℂ) := by push_cast; ring
      rw [h7, Complex.star_def, Complex.conj_ofReal]
    simp only [s1, s2] at e
    linear_combination (390625 / 56448 : ℂ) * e
  refine ⟨M i0 i1 i0 i1, M i0 i1 i1 i0, fun i j k l => ?_⟩
  by_cases h1 : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h1
    by_cases hij : i = j
    · subst hij
      simp [hG, hγ]
    · have hji : ¬ (j = i) := fun e => hij e.symm
      simp [hA i j hij, hij, hji]
  · by_cases h2 : i = l ∧ j = k
    · obtain ⟨rfl, rfl⟩ := h2
      have hij : i ≠ j := by
        intro e
        apply h1
        exact ⟨e, e.symm⟩
      simp [hB i j hij, h1]
    · rw [z i j k l (by tauto)]
      simp [h1, h2]

/-! ### Haar averages -/

section Haar
open QAdvFew.PoQOracle.Supplement

/-- `U B U†` -/
def cjm {ι : Type} [Fintype ι] [DecidableEq ι] (U B : Matrix ι ι ℂ) : Matrix ι ι ℂ := U * B * star U

lemma cont_cjm {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (i k : ι) :
    Continuous (fun U : Matrix.unitaryGroup ι ℂ =>
      cjm (U : Matrix ι ι ℂ) B i k) := by
  have h1 : Continuous (fun U : Matrix.unitaryGroup ι ℂ =>
      (U : Matrix ι ι ℂ)) := continuous_subtype_val
  have h2 : Continuous (fun U : Matrix.unitaryGroup ι ℂ =>
      (U : Matrix ι ι ℂ) * B * star (U : Matrix ι ι ℂ)) :=
    (h1.matrix_mul continuous_const).matrix_mul h1.star
  exact h2.matrix_elem i k

lemma integ {ι : Type} [Fintype ι] [DecidableEq ι] (B1 B2 : Matrix ι ι ℂ) (p r q s : ι) :
    Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      cjm (U : Matrix ι ι ℂ) B1 p r * cjm (U : Matrix ι ι ℂ) B2 q s)
      (haarU ι) :=
  ((cont_cjm B1 p r).mul (cont_cjm B2 q s)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma int_sum4 {G : Type*} [MeasurableSpace G] {μ : Measure G} {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → ι → ι → ι → ℂ) (g : ι → ι → ι → ι → G → ℂ)
    (hg : ∀ p r q s, Integrable (g p r q s) μ) :
    ∫ U, ∑ p, ∑ r, ∑ q, ∑ s, c p r q s * g p r q s U ∂μ =
      ∑ p, ∑ r, ∑ q, ∑ s, c p r q s * ∫ U, g p r q s U ∂μ := by
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun r _ =>
    integrable_finsetSum _ (fun q _ => integrable_finsetSum _ (fun s _ =>
      (hg p r q s).const_mul (c p r q s)))))]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ (fun q _ =>
    integrable_finsetSum _ (fun s _ => (hg p r q s).const_mul (c p r q s))))]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [integral_finsetSum _ (fun q _ => integrable_finsetSum _ (fun s _ =>
    (hg p r q s).const_mul (c p r q s)))]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [integral_finsetSum _ (fun s _ => (hg p r q s).const_mul (c p r q s))]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [integral_const_mul]

lemma int_sum2 {G : Type*} [MeasurableSpace G] {μ : Measure G} {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → ι → G → ℂ) (hg : ∀ i j, Integrable (g i j) μ) :
    ∫ U, ∑ i, ∑ j, g i j U ∂μ = ∑ i, ∑ j, ∫ U, g i j U ∂μ := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hg i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hg i j)]

/-- the second-moment array `M_{ij,kl} = 𝔼 (U B₁ U†)_{ik} (U B₂ U†)_{jl}` -/
noncomputable def Mf {ι : Type} [Fintype ι] [DecidableEq ι] (B1 B2 : Matrix ι ι ℂ) (i j k l : ι) : ℂ :=
  ∫ U, cjm (U : Matrix ι ι ℂ) B1 i k * cjm (U : Matrix ι ι ℂ) B2 j l
    ∂haarU ι

lemma cjm_mul {ι : Type} [Fintype ι] [DecidableEq ι] (V U B : Matrix ι ι ℂ) (a b : ι) :
    cjm (V * U) B a b = ∑ p, ∑ r, V a p * cjm U B p r * star (V b r) := by
  have h : cjm (V * U) B = V * cjm U B * star V := by
    simp only [cjm, star_mul, Matrix.mul_assoc]
  rw [h]
  simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma Mf_inv {ι : Type} [Fintype ι] [DecidableEq ι] (B1 B2 : Matrix ι ι ℂ) (V : Matrix ι ι ℂ)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) : InvUnder (Mf B1 B2) V := by
  intro i j k l
  haveI : (haarU ι).IsMulLeftInvariant :=
    MeasureTheory.Measure.isMulLeftInvariant_haarMeasure _
  let W : Matrix.unitaryGroup ι ℂ := ⟨V, hV⟩
  have hW : ∀ U : Matrix.unitaryGroup ι ℂ,
      ((W * U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
        V * (U : Matrix ι ι ℂ) := fun U => rfl
  unfold Mf
  rw [← integral_mul_left_eq_self _ W]
  simp only [hW, cjm_mul]
  have expand : ∀ U : Matrix.unitaryGroup ι ℂ,
      (∑ p, ∑ r, V i p * cjm (U : Matrix ι ι ℂ) B1 p r * star (V k r)) *
        (∑ q, ∑ s, V j q * cjm (U : Matrix ι ι ℂ) B2 q s * star (V l s)) =
      ∑ p, ∑ r, ∑ q, ∑ s, (V i p * star (V k r)) * (V j q * star (V l s)) *
        (cjm (U : Matrix ι ι ℂ) B1 p r * cjm (U : Matrix ι ι ℂ) B2 q s) := by
    intro U
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ =>
      Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun s _ => by ring))))
  simp only [expand]
  exact int_sum4 (fun p r q s => (V i p * star (V k r)) * (V j q * star (V l s)))
    (fun p r q s (U : Matrix.unitaryGroup ι ℂ) => cjm (U : Matrix ι ι ℂ) B1 p r *
      cjm (U : Matrix ι ι ℂ) B2 q s) (fun p r q s => integ B1 B2 p r q s)

lemma unit_star_mul {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) :
    star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

lemma trace_cjm {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) (B : Matrix ι ι ℂ) :
    (cjm (U : Matrix ι ι ℂ) B).trace = B.trace := by
  unfold cjm
  rw [Matrix.trace_mul_cycle, unit_star_mul, Matrix.one_mul]

lemma Mf_tr1 {ι : Type} [Fintype ι] [DecidableEq ι] (B1 B2 : Matrix ι ι ℂ) :
    ∑ i, ∑ j, Mf B1 B2 i j i j = B1.trace * B2.trace := by
  unfold Mf
  rw [← int_sum2 (fun i j (U : Matrix.unitaryGroup ι ℂ) => cjm (U : Matrix ι ι ℂ) B1 i i *
      cjm (U : Matrix ι ι ℂ) B2 j j) (fun i j => integ B1 B2 i i j j)]
  have hpt : ∀ U : Matrix.unitaryGroup ι ℂ,
      ∑ i, ∑ j, cjm (U : Matrix ι ι ℂ) B1 i i *
        cjm (U : Matrix ι ι ℂ) B2 j j = B1.trace * B2.trace := by
    intro U
    rw [← Finset.sum_mul_sum, ← trace_cjm U B1, ← trace_cjm U B2]
    rfl
  simp only [hpt]
  simp

lemma Mf_tr2 {ι : Type} [Fintype ι] [DecidableEq ι] (B1 B2 : Matrix ι ι ℂ) :
    ∑ i, ∑ j, Mf B1 B2 i j j i = (B1 * B2).trace := by
  unfold Mf
  rw [← int_sum2 (fun i j (U : Matrix.unitaryGroup ι ℂ) => cjm (U : Matrix ι ι ℂ) B1 i j *
      cjm (U : Matrix ι ι ℂ) B2 j i) (fun i j => integ B1 B2 i j j i)]
  have hpt : ∀ U : Matrix.unitaryGroup ι ℂ,
      ∑ i, ∑ j, cjm (U : Matrix ι ι ℂ) B1 i j *
        cjm (U : Matrix ι ι ℂ) B2 j i = (B1 * B2).trace := by
    intro U
    have h : cjm (U : Matrix ι ι ℂ) B1 * cjm (U : Matrix ι ι ℂ) B2 =
        cjm (U : Matrix ι ι ℂ) (B1 * B2) := by
      unfold cjm
      calc (U : Matrix ι ι ℂ) * B1 * star (U : Matrix ι ι ℂ) *
            ((U : Matrix ι ι ℂ) * B2 * star (U : Matrix ι ι ℂ))
          = (U : Matrix ι ι ℂ) * B1 *
              (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) * B2 *
              star (U : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [unit_star_mul, Matrix.mul_one, Matrix.mul_assoc _ B1 B2]
    rw [← trace_cjm U (B1 * B2), ← h]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp only [hpt]
  simp

end Haar

/-! ### Lemma 7.4 specifics -/

section L74spec
open QAdvFew.PoQOracle.Supplement ChanTomoPT

lemma anc_trace {d2 r : ℕ} (Z : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) (i j : Fin r) :
    Matrix.trace (ancUnit d2 r i j * Z) = ∑ b, Z (b, j) (b, i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ancUnit, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Fintype.sum_eq_single i (fun c hc => ?_)]
  · rw [Fintype.sum_eq_single (b, j) (fun q hq => ?_)]
    · simp
    · have hn : ¬ (b = q.1 ∧ i = i ∧ q.2 = j) := by
        rintro ⟨h1, -, h3⟩
        exact hq (Prod.ext h1.symm h3)
      rw [if_neg hn, zero_mul]
  · apply Finset.sum_eq_zero
    intro q _
    simp [hc]

lemma cjm_herm {ι : Type} [Fintype ι] [DecidableEq ι] (U P : Matrix ι ι ℂ) (hP : Pᴴ = P) :
    (cjm U P)ᴴ = cjm U P := by
  simp [cjm, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, hP, Matrix.mul_assoc]

lemma norm_sq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- the integrand rewritten through `Z = U P U†`, `P = Δ Δ†` -/
lemma integrand_eq {d1 d2 r : ℕ} (Δ : Matrix (Fin d2 × Fin r) (Fin d1) ℂ)
    (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) (i j : Fin r) :
    ‖Matrix.trace (Δᴴ * star U * ancUnit d2 r i j * U * Δ)‖ ^ 2 =
      (∑ b, ∑ b', cjm U (Δ * Δᴴ) (b, j) (b, i) * cjm U (Δ * Δᴴ) (b', i) (b', j)).re := by
  have htr : Matrix.trace (Δᴴ * star U * ancUnit d2 r i j * U * Δ) =
      Matrix.trace (ancUnit d2 r i j * cjm U (Δ * Δᴴ)) := by
    calc Matrix.trace (Δᴴ * star U * ancUnit d2 r i j * U * Δ)
        = Matrix.trace (Δ * (Δᴴ * star U * ancUnit d2 r i j * U)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Δ * Δᴴ * star U) * (ancUnit d2 r i j * U)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((ancUnit d2 r i j * U) * (Δ * Δᴴ * star U)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (ancUnit d2 r i j * cjm U (Δ * Δᴴ)) := by
          simp only [cjm, Matrix.mul_assoc]
  rw [htr, anc_trace, norm_sq_eq_re]
  have hH : (cjm U (Δ * Δᴴ))ᴴ = cjm U (Δ * Δᴴ) :=
    cjm_herm U _ (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
  have hs : ∀ x y, star (cjm U (Δ * Δᴴ) x y) = cjm U (Δ * Δᴴ) y x := by
    intro x y
    have := congrFun (congrFun hH y) x
    rw [Matrix.conjTranspose_apply] at this
    exact this
  rw [star_sum]
  simp only [hs]
  rw [Finset.sum_mul_sum]

end L74spec

lemma final_ineq (d1 d2 r k : ℝ) (hk : 1 ≤ k) (hr : 1 ≤ r) (hd2 : 0 ≤ d2) (hd1 : 0 ≤ d1)
    (hD : 2 ≤ d2 * r) (h2 : r ≤ k * d1 * d2) :
    (r * d1 ^ 2 * (d2 ^ 2 - 1) + d1 * d2 * (r ^ 2 - 1)) / ((d2 * r) ^ 2 - 1) ≤
      2 * (1 + k) * d1 ^ 2 / r := by
  have hD2 : 0 < (d2 * r) ^ 2 - 1 := by nlinarith
  rw [div_le_div_iff₀ hD2 (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by positivity : (0:ℝ) ≤ d1 * d2 * r ^ 2),
    mul_nonneg (by linarith : (0:ℝ) ≤ 1 + k)
      (mul_nonneg (by nlinarith : (0:ℝ) ≤ (d2 * r) ^ 2 - 2) (sq_nonneg d1)),
    sq_nonneg (r * d1), mul_nonneg (mul_nonneg hd1 hd2) (by linarith : (0:ℝ) ≤ r)]

end L74

open L74 in
theorem solution (d1 d2 r : ℕ) (k : ℝ) (hk : 1 ≤ k) (h1 : (d1 : ℝ) / d2 ≤ r)
    (h2 : (r : ℝ) ≤ k * d1 * d2) (Δ : Matrix (Fin d2 × Fin r) (Fin d1) ℂ) (hΔ : ChanTomoPT.IsIsometry Δ) :
    (∀ i j : Fin r, Integrable (fun U : Matrix.unitaryGroup (Fin d2 × Fin r) ℂ =>
        ‖Matrix.trace (Δᴴ * star (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) * ChanTomoPT.ancUnit d2 r i j *
          (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) * Δ)‖ ^ 2)
        (QAdvFew.PoQOracle.Supplement.haarU (Fin d2 × Fin r))) ∧
    ∑ i : Fin r, ∑ j : Fin r, ∫ U, ‖Matrix.trace (Δᴴ *
        star (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) * ChanTomoPT.ancUnit d2 r i j *
          (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) * Δ)‖ ^ 2
        ∂QAdvFew.PoQOracle.Supplement.haarU (Fin d2 × Fin r) ≤ 2 * (1 + k) * (d1 : ℝ) ^ 2 / r := by
  have hcont : ∀ i j : Fin r, Continuous (fun U : Matrix.unitaryGroup (Fin d2 × Fin r) ℂ =>
      ‖Matrix.trace (Δᴴ * star (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) *
        ChanTomoPT.ancUnit d2 r i j * (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) * Δ)‖ ^ 2) := by
    intro i j
    have hU : Continuous (fun U : Matrix.unitaryGroup (Fin d2 × Fin r) ℂ =>
        (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ)) := continuous_subtype_val
    exact (((((continuous_const.matrix_mul hU.star).matrix_mul continuous_const).matrix_mul
      hU).matrix_mul continuous_const).matrix_trace.norm).pow 2
  have hint : ∀ i j : Fin r, Integrable (fun U : Matrix.unitaryGroup (Fin d2 × Fin r) ℂ =>
      ‖Matrix.trace (Δᴴ * star (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) *
        ChanTomoPT.ancUnit d2 r i j * (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) * Δ)‖ ^ 2)
      (QAdvFew.PoQOracle.Supplement.haarU (Fin d2 × Fin r)) := fun i j =>
    (hcont i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hint, ?_⟩
  by_cases hr0 : r = 0
  · subst hr0
    simp
  by_cases hd20 : d2 = 0
  · subst hd20
    have hd1 : d1 = 0 := by
      by_contra hne
      have h := congrFun (congrFun hΔ ⟨0, by omega⟩) ⟨0, by omega⟩
      simp [Matrix.mul_apply] at h
    subst hd1
    simp
  have hr1 : 1 ≤ r := by omega
  have hd21 : 1 ≤ d2 := by omega
  by_cases hDlt : d2 * r < 2
  · have hd2 : d2 = 1 := by
      rcases Nat.lt_or_ge d2 2 with h | h
      · omega
      · nlinarith
    have hr : r = 1 := by
      rcases Nat.lt_or_ge r 2 with h | h
      · omega
      · nlinarith
    subst hd2
    subst hr
    have hE : ∀ i j : Fin 1, ChanTomoPT.ancUnit 1 1 i j = 1 := by
      intro i j
      have hij : i = j := Subsingleton.elim i j
      subst hij
      ext p q
      have hpq : p = q := Subsingleton.elim p q
      subst hpq
      have hi : p.2 = i := Subsingleton.elim _ _
      simp [ChanTomoPT.ancUnit, hi]
    have hpt : ∀ (i j : Fin 1) (U : Matrix.unitaryGroup (Fin 1 × Fin 1) ℂ),
        ‖Matrix.trace (Δᴴ * star (U : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) *
          ChanTomoPT.ancUnit 1 1 i j * (U : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) * Δ)‖ ^ 2 =
          (d1 : ℝ) ^ 2 := by
      intro i j U
      rw [hE i j, Matrix.mul_one, Matrix.mul_assoc Δᴴ, unit_star_mul, Matrix.mul_one]
      have hΔ' : Δᴴ * Δ = 1 := hΔ
      rw [hΔ', Matrix.trace_one]
      simp
    simp only [hpt]
    simp only [integral_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
    nlinarith [sq_nonneg (d1 : ℝ)]
  push Not at hDlt
  obtain ⟨i0, i1, h01⟩ := Fintype.exists_pair_of_one_lt_card
    (α := Fin d2 × Fin r) (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
  set P : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ := Δ * Δᴴ with hP
  obtain ⟨α, β, hM⟩ := structure_thm i0 i1 h01 (Mf P P) (fun V hV => Mf_inv P P V hV)
  have hΔ' : Δᴴ * Δ = 1 := hΔ
  have htrP : P.trace = d1 := by
    rw [hP, Matrix.trace_mul_comm, hΔ', Matrix.trace_one, Fintype.card_fin]
  have hPP : P * P = P := by
    rw [hP]
    calc Δ * Δᴴ * (Δ * Δᴴ) = Δ * (Δᴴ * Δ) * Δᴴ := by simp only [Matrix.mul_assoc]
      _ = Δ * Δᴴ := by rw [hΔ', Matrix.mul_one]
  have t1 := Mf_tr1 P P
  have t2 := Mf_tr2 P P
  simp only [hM] at t1 t2
  have hsymm : ∀ x y : Fin d2 × Fin r, (x = y ∧ y = x) ↔ x = y :=
    fun x y => ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
  have hcard : (Fintype.card (Fin d2 × Fin r) : ℂ) = (d2 : ℂ) * r := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have e1 : α * ((d2 : ℂ) * r) ^ 2 + β * ((d2 : ℂ) * r) = (d1 : ℂ) * d1 := by
    rw [← htrP, ← t1, ← hcard]
    simp only [and_self, if_true, mul_one, hsymm, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have e2 : α * ((d2 : ℂ) * r) + β * ((d2 : ℂ) * r) ^ 2 = (d1 : ℂ) := by
    rw [← htrP, ← hPP, ← t2, ← hcard]
    simp only [and_self, if_true, mul_one, hsymm, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsymm2 : ∀ b b' : Fin d2, (b = b' ∧ b' = b) ↔ b = b' :=
    fun x y => ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
  have hterm : ∀ i j : Fin r, ∫ U, ‖Matrix.trace (Δᴴ *
        star (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) * ChanTomoPT.ancUnit d2 r i j *
          (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) * Δ)‖ ^ 2
        ∂QAdvFew.PoQOracle.Supplement.haarU (Fin d2 × Fin r) =
      (α * (if i = j then (d2 : ℂ) ^ 2 else 0) + β * d2).re := by
    intro i j
    have hpt : ∀ U : Matrix.unitaryGroup (Fin d2 × Fin r) ℂ,
        ‖Matrix.trace (Δᴴ * star (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) *
          ChanTomoPT.ancUnit d2 r i j * (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) * Δ)‖ ^ 2 =
        RCLike.re (∑ b, ∑ b', cjm (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) P (b, j) (b, i) *
          cjm (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) P (b', i) (b', j)) :=
      fun U => integrand_eq Δ (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) i j
    simp only [hpt]
    have hintC : Integrable (fun U : Matrix.unitaryGroup (Fin d2 × Fin r) ℂ =>
        ∑ b, ∑ b', cjm (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) P (b, j) (b, i) *
          cjm (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) P (b', i) (b', j))
        (QAdvFew.PoQOracle.Supplement.haarU (Fin d2 × Fin r)) :=
      integrable_finsetSum _ (fun b _ => integrable_finsetSum _ (fun b' _ =>
        integ P P (b, j) (b, i) (b', i) (b', j)))
    rw [integral_re hintC]
    change Complex.re _ = Complex.re _
    congr 1
    rw [int_sum2 (fun b b' (U : Matrix.unitaryGroup (Fin d2 × Fin r) ℂ) =>
        cjm (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) P (b, j) (b, i) *
          cjm (U : Matrix (Fin d2 × Fin r) (Fin d2 × Fin r) ℂ) P (b', i) (b', j))
      (fun b b' => integ P P (b, j) (b, i) (b', i) (b', j))]
    show ∑ b, ∑ b', Mf P P (b, j) (b', i) (b, i) (b', j) = _
    simp only [hM]
    by_cases hij : i = j
    · subst hij
      simp only [Prod.mk.injEq, and_self, true_and, and_true, hsymm2, if_true, mul_one,
        Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · have hji : ¬ j = i := fun h => hij (h.symm)
      simp only [Prod.mk.injEq, true_and, and_true, hsymm2, hij, hji, if_false, and_false,
        false_and, mul_zero, zero_add, mul_one, Finset.sum_add_distrib, mul_ite,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_const_zero]
      ring
  simp only [hterm]
  have hre : ∑ i : Fin r, ∑ j : Fin r, (α * (if i = j then (d2 : ℂ) ^ 2 else 0) + β * d2).re =
      (∑ i : Fin r, ∑ j : Fin r, (α * (if i = j then (d2 : ℂ) ^ 2 else 0) + β * d2)).re := by
    simp only [Complex.re_sum]
  rw [hre]
  have hS : (∑ i : Fin r, ∑ j : Fin r, (α * (if i = j then (d2 : ℂ) ^ 2 else 0) + β * d2)) =
      α * (d2 : ℂ) ^ 2 * r + β * d2 * (r : ℂ) ^ 2 := by
    simp only [Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hS]
  have hkey : (α * (d2 : ℂ) ^ 2 * r + β * d2 * (r : ℂ) ^ 2) * (((d2 : ℂ) * r) ^ 2 - 1) =
      ((r : ℂ) * (d1 : ℂ) ^ 2 * ((d2 : ℂ) ^ 2 - 1) + (d1 : ℂ) * d2 * ((r : ℂ) ^ 2 - 1)) := by
    linear_combination ((r : ℂ) * ((d2 : ℂ) ^ 2 - 1)) * e1 + ((d2 : ℂ) * ((r : ℂ) ^ 2 - 1)) * e2
  have hDR : (2 : ℝ) ≤ (d2 : ℝ) * r := by exact_mod_cast hDlt
  have hne : (((d2 : ℝ) * r) ^ 2 - 1) ≠ 0 := by nlinarith
  have hneC : (((d2 : ℂ) * r) ^ 2 - 1) ≠ 0 := by
    have h' : (((d2 : ℂ) * r) ^ 2 - 1) = ((((d2 : ℝ) * r) ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h']
    exact_mod_cast hne
  have hSreal : α * (d2 : ℂ) ^ 2 * r + β * d2 * (r : ℂ) ^ 2 =
      (((((r : ℝ) * (d1 : ℝ) ^ 2 * ((d2 : ℝ) ^ 2 - 1) + (d1 : ℝ) * d2 * ((r : ℝ) ^ 2 - 1)) /
        (((d2 : ℝ) * r) ^ 2 - 1)) : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff hneC]
    exact hkey
  rw [hSreal, Complex.ofReal_re]
  have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  exact final_ineq (d1 : ℝ) (d2 : ℝ) (r : ℝ) k hk hr1R (by positivity) (by positivity) hDR h2
