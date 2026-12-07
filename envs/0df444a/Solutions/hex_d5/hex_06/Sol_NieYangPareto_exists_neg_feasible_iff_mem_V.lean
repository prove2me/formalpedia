-- Prove2me | solution 1 for NieYangPareto.exists_neg_feasible_iff_mem_V
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:38:30.27326+00:00
-- url     : https://prove2.me/submissions/6f65d2fe-afad-46b6-9b36-38d1e389b3a8

import Mathlib
import Definitions.hex_7c.hex_48.Def_NieYangPareto_MOP
import Definitions.hex_39.hex_15.Def_NieYangPareto_MOP_V
import Definitions.hex_70.hex_fb.Def_NieYangPareto_Programs

open MeasureTheory NieYangPareto

lemma nyp_pair_smul {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (c : ℝ) (y : Tms n d) :
    pair p (c • y) = c * pair p y := by
  simp only [pair, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma nyp_pair_sub_C {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (c : ℝ) (y : Tms n d) :
    pair (p - MvPolynomial.C c) y = pair p y - c * y (TmsIndex.zero n d) := by
  have : pair (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) y = c * y (TmsIndex.zero n d) := by
    unfold pair
    rw [Finset.sum_eq_single (TmsIndex.zero n d)]
    · simp [TmsIndex.zero, MvPolynomial.coeff_C]
    · intro b _ hb
      have : (0 : Fin n →₀ ℕ) ≠ b.1 := fun h => hb (Subtype.ext h.symm)
      simp [MvPolynomial.coeff_C, this]
    · simp
  rw [← this]
  simp [pair, MvPolynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib]

lemma nyp_continuous_pair {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun y : Tms n d => pair p y) := by
  unfold pair
  fun_prop

lemma nyp_momentCone_smul {n d : ℕ} {K : Set (Fin n → ℝ)} {y : Tms n d}
    (hy : y ∈ momentCone K d) {c : ℝ} (hc : 0 < c) : c • y ∈ momentCone K d := by
  obtain ⟨μ, hsupp, hμ⟩ := hy
  refine ⟨ENNReal.ofReal c • μ, ?_, fun α => ⟨(hμ α).1.smul_measure ENNReal.ofReal_ne_top, ?_⟩⟩
  · intro x hx
    apply hsupp
    unfold Measure.support at hx ⊢
    refine hx.mono fun u hu => ?_
    rw [Measure.smul_apply, smul_eq_mul] at hu
    exact pos_of_ne_zero fun h => by simp [h] at hu
  · rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, Pi.smul_apply, (hμ α).2]

lemma nyp_momentCone_zero {n d : ℕ} {K : Set (Fin n → ℝ)} {y : Tms n d}
    (hy : y ∈ momentCone K d) (h0 : y (TmsIndex.zero n d) ≤ 0) : y = 0 := by
  obtain ⟨μ, -, hμ⟩ := hy
  have hone : ∀ x : Fin n → ℝ, monomialValue x (TmsIndex.zero n d).1 = 1 := by
    intro x; simp [monomialValue, TmsIndex.zero]
  have hfin : IsFiniteMeasure μ := by
    have := (hμ (TmsIndex.zero n d)).1
    simp only [hone] at this
    exact (integrable_const_iff.mp this).resolve_left one_ne_zero
  have hy0 : y (TmsIndex.zero n d) = μ.real Set.univ := by
    rw [(hμ _).2]; simp [hone]
  have hμ0 : μ = 0 := by
    rw [hy0] at h0
    have : μ.real Set.univ = 0 := le_antisymm h0 measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at this
    exact Measure.measure_univ_eq_zero.mp (this.resolve_right (measure_ne_top _ _))
  funext α
  rw [(hμ α).2, hμ0]
  simp

theorem solution {n m : ℕ} {E I : Type*} [Finite E] [Finite I]
    (P : MOP n m E I)
    (hm : 0 < m) (v : Fin m → ℝ) :
    (∃ q ∈ P.feasible33 v, q.1 < 0) ↔ v ∈ P.V := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  constructor
  · rintro ⟨⟨t, y⟩, ⟨hle, -, hy⟩, ht⟩
    simp only at hle ht hy
    -- the strict inequalities are open
    let g : Fin m → Tms n P.d → ℝ := fun i z => pair (P.f i) z - v i * z (TmsIndex.zero n P.d)
    have hopen : IsOpen {z : Tms n P.d | ∀ i, g i z < 0} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((nyp_continuous_pair _).sub (continuous_const.mul (continuous_apply _)))
          continuous_const
    have hyin : y ∈ {z : Tms n P.d | ∀ i, g i z < 0} := by
      intro i
      have := hle i
      rw [nyp_pair_sub_C] at this
      show pair (P.f i) y - v i * y (TmsIndex.zero n P.d) < 0
      linarith
    obtain ⟨y', hy'g, hy'⟩ := mem_closure_iff.mp hy _ hopen hyin
    have hpos : 0 < y' (TmsIndex.zero n P.d) := by
      by_contra hc
      have h0 := nyp_momentCone_zero hy' (not_lt.mp hc)
      have := hy'g ⟨0, hm⟩
      simp [g, h0, pair] at this
    refine ⟨(y' (TmsIndex.zero n P.d))⁻¹ • y', nyp_momentCone_smul hy' (inv_pos.mpr hpos), ?_,
      fun i => ?_⟩
    · simp [hpos.ne']
    · rw [nyp_pair_smul]
      have := hy'g i
      simp only [g] at this
      rw [inv_mul_lt_iff₀ hpos]
      linarith
  · rintro ⟨y, hy, hy0, hlt⟩
    let s : Fin m → ℝ := fun i => v i - pair (P.f i) y
    have hs : ∀ i, 0 < s i := fun i => sub_pos.mpr (hlt i)
    let ε : ℝ := (Finset.univ.inf' Finset.univ_nonempty s) / 2
    have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty s :=
      (Finset.lt_inf'_iff _).mpr fun i _ => hs i
    have hε : 0 < ε := by positivity
    have hεs : ∀ i, ε ≤ s i := fun i => by
      have := Finset.inf'_le s (Finset.mem_univ i)
      simp only [ε]; linarith
    have hD : 0 < ∑ i, s i - m * ε := by
      have : ∑ i, s i - m * ε = ∑ i, (s i - ε) := by simp [Finset.sum_sub_distrib]
      rw [this]
      have h1 : ∀ i, ε ≤ s i - ε := fun i => by
        have := Finset.inf'_le s (Finset.mem_univ i); simp only [ε]; linarith
      calc (0 : ℝ) < ∑ _i : Fin m, ε := by simp [hε, hm]
        _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i
    set D := ∑ i, s i - m * ε
    set lam := D⁻¹
    have hlam : 0 < lam := inv_pos.mpr hD
    have hpair : ∀ i, pair (P.f i - MvPolynomial.C (v i)) (lam • y) = -(lam * s i) := by
      intro i
      rw [nyp_pair_sub_C, nyp_pair_smul]
      simp only [Pi.smul_apply, smul_eq_mul, hy0, s]
      ring
    refine ⟨(-(lam * ε), lam • y), ⟨fun i => ?_, ?_, subset_closure (nyp_momentCone_smul hy hlam)⟩,
      ?_⟩
    · simp only [hpair]
      nlinarith [hεs i]
    · simp only [hpair, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have : lam * D = 1 := inv_mul_cancel₀ hD.ne'
      simp only [D] at this
      linarith
    · simp only; nlinarith
