-- Prove2me | solution 1 for ChanTomoPT.corollary_7_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:21:24.375918+00:00
-- url     : https://prove2.me/submissions/1cb53688-4827-47c6-81e4-2ec87dd0895f

import Mathlib
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation

open Matrix MeasureTheory
open scoped ComplexOrder

namespace Cor713

/-- invariance of a 4-index array under conjugation by `V ⊗ V` -/
def InvUnder {d : ℕ} (M : Fin d → Fin d → Fin d → Fin d → ℂ) (V : Matrix (Fin d) (Fin d) ℂ) :
    Prop :=
  ∀ i j k l, M i j k l = ∑ p, ∑ r, ∑ q, ∑ s,
    (V i p * star (V k r)) * (V j q * star (V l s)) * M p q r s

/-- monomial matrix `V i p = [p = π i] c i` -/
def monoM {d : ℕ} (π : Equiv.Perm (Fin d)) (c : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i p => if p = π i then c i else 0

lemma monoM_unitary {d : ℕ} (π : Equiv.Perm (Fin d)) (c : Fin d → ℂ)
    (hc : ∀ i, star (c i) * c i = 1) :
    monoM π c ∈ Matrix.unitaryGroup (Fin d) ℂ := by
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

lemma inv_mono {d : ℕ} (M : Fin d → Fin d → Fin d → Fin d → ℂ) (π : Equiv.Perm (Fin d))
    (c : Fin d → ℂ) (h : InvUnder M (monoM π c)) (i j k l : Fin d) :
    M i j k l = c i * star (c k) * (c j * star (c l)) * M (π i) (π j) (π k) (π l) := by
  rw [h i j k l]
  simp only [monoM, Matrix.of_apply]
  rw [Fintype.sum_eq_single (π i) (fun p hp => by simp [hp])]
  rw [Fintype.sum_eq_single (π k) (fun r hr => by simp [hr])]
  rw [Fintype.sum_eq_single (π j) (fun q hq => by simp [hq])]
  rw [Fintype.sum_eq_single (π l) (fun s hs => by simp [hs])]
  simp

/-- the phase vector with `I` at `a` -/
def ph {d : ℕ} (a : Fin d) : Fin d → ℂ := fun x => if x = a then Complex.I else 1

lemma ph_unit {d : ℕ} (a : Fin d) (x : Fin d) : star (ph a x) * ph a x = 1 := by
  unfold ph
  split_ifs
  · simp [Complex.ext_iff]
  · simp

lemma vanish {d : ℕ} (M : Fin d → Fin d → Fin d → Fin d → ℂ)
    (h : ∀ V ∈ Matrix.unitaryGroup (Fin d) ℂ, InvUnder M V) (i j k l : Fin d)
    (hn : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) : M i j k l = 0 := by
  have key : ∀ a : Fin d, M i j k l =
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

lemma perm_inv {d : ℕ} (M : Fin d → Fin d → Fin d → Fin d → ℂ)
    (h : ∀ V ∈ Matrix.unitaryGroup (Fin d) ℂ, InvUnder M V) (π : Equiv.Perm (Fin d))
    (i j k l : Fin d) : M i j k l = M (π i) (π j) (π k) (π l) := by
  have := inv_mono M π (fun _ => 1)
    (h _ (monoM_unitary _ _ (fun _ => by simp))) i j k l
  simpa using this

/-! ### A Householder reflection with two nonzero entries in its first row -/

/-- Householder vector `(3/5, 4/5, 0, …)` -/
noncomputable def hv {d : ℕ} (i0 i1 : Fin d) : Fin d → ℂ :=
  fun p => if p = i0 then 3 / 5 else if p = i1 then 4 / 5 else 0

noncomputable def hP {d : ℕ} (i0 i1 : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => hv i0 i1 a * star (hv i0 i1 b)

noncomputable def hH {d : ℕ} (i0 i1 : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  1 - (2 : ℂ) • hP i0 i1

lemma hv_star {d : ℕ} (i0 i1 : Fin d) (p : Fin d) : star (hv i0 i1 p) = hv i0 i1 p := by
  unfold hv
  split_ifs
  · simp [Complex.ext_iff]
  · simp [Complex.ext_iff]
  · simp

lemma hv_norm {d : ℕ} (i0 i1 : Fin d) (h01 : i0 ≠ i1) :
    ∑ m, star (hv i0 i1 m) * hv i0 i1 m = 1 := by
  rw [Fintype.sum_eq_add i0 i1 h01]
  · simp only [hv_star]
    simp only [hv, if_true, if_neg h01.symm]
    norm_num
  · intro x hx
    simp [hv, hx.1, hx.2]

lemma hP_star {d : ℕ} (i0 i1 : Fin d) : star (hP i0 i1) = hP i0 i1 := by
  ext a b
  simp only [hP, Matrix.star_apply, Matrix.of_apply, star_mul', star_star, hv_star]
  ring

lemma hP_sq {d : ℕ} (i0 i1 : Fin d) (h01 : i0 ≠ i1) : hP i0 i1 * hP i0 i1 = hP i0 i1 := by
  ext a b
  simp only [hP, Matrix.mul_apply, Matrix.of_apply]
  have hn := hv_norm i0 i1 h01
  calc ∑ m, hv i0 i1 a * star (hv i0 i1 m) * (hv i0 i1 m * star (hv i0 i1 b))
      = hv i0 i1 a * star (hv i0 i1 b) * ∑ m, star (hv i0 i1 m) * hv i0 i1 m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        ring
    _ = hv i0 i1 a * star (hv i0 i1 b) := by rw [hn, mul_one]

lemma hH_unitary {d : ℕ} (i0 i1 : Fin d) (h01 : i0 ≠ i1) :
    hH i0 i1 ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hs : star (hH i0 i1) = hH i0 i1 := by
    simp only [hH, star_sub, star_one, star_smul, hP_star]
    simp
  rw [hs]
  unfold hH
  have hsq := hP_sq i0 i1 h01
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hsq]
  module

lemma hH_row {d : ℕ} (i0 i1 : Fin d) (h01 : i0 ≠ i1) :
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

lemma sum4 {d : ℕ} (i0 i1 : Fin d) (g : Fin d → ℂ)
    (hg : ∀ x, x ≠ i0 → x ≠ i1 → g x = 0) (M : Fin d → Fin d → Fin d → Fin d → ℂ) :
    ∑ p, ∑ r, ∑ q, ∑ s, (g p * star (g r)) * (g q * star (g s)) * M p q r s =
      ∑ p ∈ ({i0, i1} : Finset (Fin d)), ∑ r ∈ ({i0, i1} : Finset (Fin d)),
        ∑ q ∈ ({i0, i1} : Finset (Fin d)), ∑ s ∈ ({i0, i1} : Finset (Fin d)),
          (g p * star (g r)) * (g q * star (g s)) * M p q r s := by
  have L : ∀ (f : Fin d → ℂ), (∀ x, x ≠ i0 → x ≠ i1 → f x = 0) →
      ∑ x, f x = ∑ x ∈ ({i0, i1} : Finset (Fin d)), f x := by
    intro f hf
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hf x hx.1 hx.2
  calc ∑ p, ∑ r, ∑ q, ∑ s, (g p * star (g r)) * (g q * star (g s)) * M p q r s
      = ∑ p ∈ ({i0, i1} : Finset (Fin d)), ∑ r, ∑ q, ∑ s,
          (g p * star (g r)) * (g q * star (g s)) * M p q r s :=
        L _ (fun p hp0 hp1 => by simp [hg p hp0 hp1])
    _ = ∑ p ∈ ({i0, i1} : Finset (Fin d)), ∑ r ∈ ({i0, i1} : Finset (Fin d)), ∑ q, ∑ s,
          (g p * star (g r)) * (g q * star (g s)) * M p q r s :=
        Finset.sum_congr rfl (fun p _ => L _ (fun r hr0 hr1 => by simp [hg r hr0 hr1]))
    _ = ∑ p ∈ ({i0, i1} : Finset (Fin d)), ∑ r ∈ ({i0, i1} : Finset (Fin d)),
          ∑ q ∈ ({i0, i1} : Finset (Fin d)), ∑ s,
          (g p * star (g r)) * (g q * star (g s)) * M p q r s :=
        Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ =>
          L _ (fun q hq0 hq1 => by simp [hg q hq0 hq1])))
    _ = _ :=
        Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ =>
          Finset.sum_congr rfl (fun q _ => L _ (fun s hs0 hs1 => by simp [hg s hs0 hs1]))))

/-! ### The commutant of `{V ⊗ V}`: invariant arrays are combinations of `1` and the swap -/

theorem structure_thm {d : ℕ} (hd : 2 ≤ d) (M : Fin d → Fin d → Fin d → Fin d → ℂ)
    (h : ∀ V ∈ Matrix.unitaryGroup (Fin d) ℂ, InvUnder M V) :
    ∃ α β : ℂ, ∀ i j k l, M i j k l =
      α * (if i = k ∧ j = l then 1 else 0) + β * (if i = l ∧ j = k then 1 else 0) := by
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  set i1 : Fin d := ⟨1, by omega⟩ with hi1
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have trans2 : ∀ i j : Fin d, i ≠ j → ∃ π : Equiv.Perm (Fin d), π i = i0 ∧ π j = i1 := by
    intro i j hij
    let τ1 : Equiv.Perm (Fin d) := Equiv.swap i0 i
    let σ : Equiv.Perm (Fin d) := (Equiv.swap (τ1 i1) j) * τ1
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
def cjm {d : ℕ} (U B : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := U * B * star U

lemma cont_cjm {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (i k : Fin d) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      cjm (U : Matrix (Fin d) (Fin d) ℂ) B i k) := by
  have h1 : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (U : Matrix (Fin d) (Fin d) ℂ)) := continuous_subtype_val
  have h2 : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (U : Matrix (Fin d) (Fin d) ℂ) * B * star (U : Matrix (Fin d) (Fin d) ℂ)) :=
    (h1.matrix_mul continuous_const).matrix_mul h1.star
  exact h2.matrix_elem i k

lemma integ {d : ℕ} (B1 B2 : Matrix (Fin d) (Fin d) ℂ) (p r q s : Fin d) :
    Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      cjm (U : Matrix (Fin d) (Fin d) ℂ) B1 p r * cjm (U : Matrix (Fin d) (Fin d) ℂ) B2 q s)
      (haarU (Fin d)) :=
  ((cont_cjm B1 p r).mul (cont_cjm B2 q s)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma int_sum4 {G : Type*} [MeasurableSpace G] {μ : Measure G} {d : ℕ}
    (c : Fin d → Fin d → Fin d → Fin d → ℂ) (g : Fin d → Fin d → Fin d → Fin d → G → ℂ)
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

lemma int_sum2 {G : Type*} [MeasurableSpace G] {μ : Measure G} {d : ℕ}
    (g : Fin d → Fin d → G → ℂ) (hg : ∀ i j, Integrable (g i j) μ) :
    ∫ U, ∑ i, ∑ j, g i j U ∂μ = ∑ i, ∑ j, ∫ U, g i j U ∂μ := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hg i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hg i j)]

/-- the second-moment array `M_{ij,kl} = 𝔼 (U B₁ U†)_{ik} (U B₂ U†)_{jl}` -/
noncomputable def Mf {d : ℕ} (B1 B2 : Matrix (Fin d) (Fin d) ℂ) (i j k l : Fin d) : ℂ :=
  ∫ U, cjm (U : Matrix (Fin d) (Fin d) ℂ) B1 i k * cjm (U : Matrix (Fin d) (Fin d) ℂ) B2 j l
    ∂haarU (Fin d)

lemma cjm_mul {d : ℕ} (V U B : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    cjm (V * U) B a b = ∑ p, ∑ r, V a p * cjm U B p r * star (V b r) := by
  have h : cjm (V * U) B = V * cjm U B * star V := by
    simp only [cjm, star_mul, Matrix.mul_assoc]
  rw [h]
  simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma Mf_inv {d : ℕ} (B1 B2 : Matrix (Fin d) (Fin d) ℂ) (V : Matrix (Fin d) (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) : InvUnder (Mf B1 B2) V := by
  intro i j k l
  haveI : (haarU (Fin d)).IsMulLeftInvariant :=
    MeasureTheory.Measure.isMulLeftInvariant_haarMeasure _
  let W : Matrix.unitaryGroup (Fin d) ℂ := ⟨V, hV⟩
  have hW : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      ((W * U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
        V * (U : Matrix (Fin d) (Fin d) ℂ) := fun U => rfl
  unfold Mf
  rw [← integral_mul_left_eq_self _ W]
  simp only [hW, cjm_mul]
  have expand : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      (∑ p, ∑ r, V i p * cjm (U : Matrix (Fin d) (Fin d) ℂ) B1 p r * star (V k r)) *
        (∑ q, ∑ s, V j q * cjm (U : Matrix (Fin d) (Fin d) ℂ) B2 q s * star (V l s)) =
      ∑ p, ∑ r, ∑ q, ∑ s, (V i p * star (V k r)) * (V j q * star (V l s)) *
        (cjm (U : Matrix (Fin d) (Fin d) ℂ) B1 p r * cjm (U : Matrix (Fin d) (Fin d) ℂ) B2 q s) := by
    intro U
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ =>
      Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun s _ => by ring))))
  simp only [expand]
  exact int_sum4 (fun p r q s => (V i p * star (V k r)) * (V j q * star (V l s)))
    (fun p r q s (U : Matrix.unitaryGroup (Fin d) ℂ) => cjm (U : Matrix (Fin d) (Fin d) ℂ) B1 p r *
      cjm (U : Matrix (Fin d) (Fin d) ℂ) B2 q s) (fun p r q s => integ B1 B2 p r q s)

lemma unit_star_mul {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    star (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

lemma trace_cjm {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) :
    (cjm (U : Matrix (Fin d) (Fin d) ℂ) B).trace = B.trace := by
  unfold cjm
  rw [Matrix.trace_mul_cycle, unit_star_mul, Matrix.one_mul]

lemma Mf_tr1 {d : ℕ} (B1 B2 : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i, ∑ j, Mf B1 B2 i j i j = B1.trace * B2.trace := by
  unfold Mf
  rw [← int_sum2 (fun i j (U : Matrix.unitaryGroup (Fin d) ℂ) => cjm (U : Matrix (Fin d) (Fin d) ℂ) B1 i i *
      cjm (U : Matrix (Fin d) (Fin d) ℂ) B2 j j) (fun i j => integ B1 B2 i i j j)]
  have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      ∑ i, ∑ j, cjm (U : Matrix (Fin d) (Fin d) ℂ) B1 i i *
        cjm (U : Matrix (Fin d) (Fin d) ℂ) B2 j j = B1.trace * B2.trace := by
    intro U
    rw [← Finset.sum_mul_sum, ← trace_cjm U B1, ← trace_cjm U B2]
    rfl
  simp only [hpt]
  simp

lemma Mf_tr2 {d : ℕ} (B1 B2 : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i, ∑ j, Mf B1 B2 i j j i = (B1 * B2).trace := by
  unfold Mf
  rw [← int_sum2 (fun i j (U : Matrix.unitaryGroup (Fin d) ℂ) => cjm (U : Matrix (Fin d) (Fin d) ℂ) B1 i j *
      cjm (U : Matrix (Fin d) (Fin d) ℂ) B2 j i) (fun i j => integ B1 B2 i j j i)]
  have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      ∑ i, ∑ j, cjm (U : Matrix (Fin d) (Fin d) ℂ) B1 i j *
        cjm (U : Matrix (Fin d) (Fin d) ℂ) B2 j i = (B1 * B2).trace := by
    intro U
    have h : cjm (U : Matrix (Fin d) (Fin d) ℂ) B1 * cjm (U : Matrix (Fin d) (Fin d) ℂ) B2 =
        cjm (U : Matrix (Fin d) (Fin d) ℂ) (B1 * B2) := by
      unfold cjm
      calc (U : Matrix (Fin d) (Fin d) ℂ) * B1 * star (U : Matrix (Fin d) (Fin d) ℂ) *
            ((U : Matrix (Fin d) (Fin d) ℂ) * B2 * star (U : Matrix (Fin d) (Fin d) ℂ))
          = (U : Matrix (Fin d) (Fin d) ℂ) * B1 *
              (star (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)) * B2 *
              star (U : Matrix (Fin d) (Fin d) ℂ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [unit_star_mul, Matrix.mul_one, Matrix.mul_assoc _ B1 B2]
    rw [← trace_cjm U (B1 * B2), ← h]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp only [hpt]
  simp

end Haar

/-! ### Assembly -/

lemma tr_expand {d : ℕ} (U A1 B1 A2 B2 : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (U * B1 * star U * A1 * U * B2 * star U * A2) =
      ∑ i, ∑ l, ∑ j, ∑ k, (A1 k j * A2 l i) * (cjm U B1 i k * cjm U B2 j l) := by
  have hprod : U * B1 * star U * A1 * U * B2 * star U * A2 = cjm U B1 * A1 * cjm U B2 * A2 := by
    simp only [cjm, Matrix.mul_assoc]
  rw [hprod]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ =>
    Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))))

lemma eval_main {d : ℕ} (A1 A2 : Matrix (Fin d) (Fin d) ℂ) (α β : ℂ) :
    ∑ i, ∑ l, ∑ j, ∑ k, (A1 k j * A2 l i) *
      (α * (if i = k ∧ j = l then 1 else 0) + β * (if i = l ∧ j = k then 1 else 0)) =
      α * (A1 * A2).trace + β * (A1.trace * A2.trace) := by
  have h1 : ∀ i l j, ∑ k, (A1 k j * A2 l i) *
      (α * (if i = k ∧ j = l then 1 else 0) + β * (if i = l ∧ j = k then 1 else 0)) =
      A1 i j * A2 l i * (α * (if j = l then 1 else 0)) +
        A1 j j * A2 l i * (β * (if i = l then 1 else 0)) := by
    intro i l j
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_eq_single i (fun k hk => by simp [Ne.symm hk])]
      simp
    · rw [Fintype.sum_eq_single j (fun k hk => by simp [Ne.symm hk])]
      simp
  simp only [h1]
  have h2 : ∀ i l, ∑ j, (A1 i j * A2 l i * (α * (if j = l then 1 else 0)) +
        A1 j j * A2 l i * (β * (if i = l then 1 else 0))) =
      A1 i l * A2 l i * α + A1.trace * (A2 l i * β * (if i = l then 1 else 0)) := by
    intro i l
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_eq_single l (fun j hj => by simp [hj])]
      simp
    · rw [Matrix.trace, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Matrix.diag]
      ring
  simp only [h2]
  have h3 : ∀ i, ∑ l, (A1 i l * A2 l i * α + A1.trace * (A2 l i * β * (if i = l then 1 else 0))) =
      α * ∑ l, A1 i l * A2 l i + A1.trace * (A2 i i * β) := by
    intro i
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun l _ => by ring)
    · rw [Fintype.sum_eq_single i (fun l hl => by simp [Ne.symm hl])]
      simp
  simp only [h3]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h4 : ∑ i, A1.trace * (A2 i i * β) = β * (A1.trace * A2.trace) := by
    rw [show A2.trace = ∑ i, A2 i i from rfl, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [h4]
  congr 1
  try simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

end Cor713

open Cor713 in
theorem solution (d : ℕ) (hd : 2 ≤ d) (A1 B1 A2 B2 : Matrix (Fin d) (Fin d) ℂ) :
    ∫ U, Matrix.trace ((U : Matrix (Fin d) (Fin d) ℂ) * B1 * star (U : Matrix (Fin d) (Fin d) ℂ) *
        A1 * (U : Matrix (Fin d) (Fin d) ℂ) * B2 * star (U : Matrix (Fin d) (Fin d) ℂ) * A2)
        ∂QAdvFew.PoQOracle.Supplement.haarU (Fin d) =
      1 / ((d : ℂ) ^ 2 - 1) * (B1.trace * B2.trace * (A1 * A2).trace +
          (B1 * B2).trace * A1.trace * A2.trace) -
        1 / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) * ((B1 * B2).trace * (A1 * A2).trace +
          B1.trace * B2.trace * A1.trace * A2.trace) := by
  obtain ⟨α, β, hM⟩ := structure_thm hd (Mf B1 B2) (fun V hV => Mf_inv B1 B2 V hV)
  have t1 := Mf_tr1 B1 B2
  have t2 := Mf_tr2 B1 B2
  simp only [hM] at t1 t2
  have hsymm : ∀ i j : Fin d, (i = j ∧ j = i) ↔ i = j :=
    fun i j => ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
  have e1 : α * (d : ℂ) ^ 2 + β * d = B1.trace * B2.trace := by
    rw [← t1]
    simp only [and_self, if_true, mul_one, hsymm, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have e2 : α * (d : ℂ) + β * (d : ℂ) ^ 2 = (B1 * B2).trace := by
    rw [← t2]
    simp only [and_self, if_true, mul_one, hsymm, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hint : ∫ U, Matrix.trace ((U : Matrix (Fin d) (Fin d) ℂ) * B1 *
        star (U : Matrix (Fin d) (Fin d) ℂ) * A1 * (U : Matrix (Fin d) (Fin d) ℂ) * B2 *
        star (U : Matrix (Fin d) (Fin d) ℂ) * A2) ∂QAdvFew.PoQOracle.Supplement.haarU (Fin d) =
      ∑ i, ∑ l, ∑ j, ∑ k, (A1 k j * A2 l i) * Mf B1 B2 i j k l := by
    simp only [tr_expand]
    exact int_sum4 (fun i l j k => A1 k j * A2 l i)
      (fun i l j k (U : Matrix.unitaryGroup (Fin d) ℂ) =>
        cjm (U : Matrix (Fin d) (Fin d) ℂ) B1 i k * cjm (U : Matrix (Fin d) (Fin d) ℂ) B2 j l)
      (fun i l j k => integ B1 B2 i k j l)
  rw [hint]
  simp only [hM]
  rw [eval_main]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℂ) ≠ 0 := by
    have : (d : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have hd1 : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    have : ((d : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
    have h' : ((d : ℂ) ^ 2 - 1) = (((d : ℝ) ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h']
    exact_mod_cast this
  have hD : (d : ℂ) * ((d : ℂ) ^ 2 - 1) ≠ 0 := mul_ne_zero hd0 hd1
  have hα : α * ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) = d * (B1.trace * B2.trace) - (B1 * B2).trace := by
    linear_combination (d : ℂ) * e1 - e2
  have hβ : β * ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) = d * (B1 * B2).trace - B1.trace * B2.trace := by
    linear_combination (d : ℂ) * e2 - e1
  have hα' : α = (d * (B1.trace * B2.trace) - (B1 * B2).trace) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) :=
    eq_div_of_mul_eq hD hα
  have hβ' : β = (d * (B1 * B2).trace - B1.trace * B2.trace) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) :=
    eq_div_of_mul_eq hD hβ
  rw [hα', hβ']
  field_simp
  ring
