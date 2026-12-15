-- Prove2me | solution 1 for OptimalSignalEnsembles.min_max_formula
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:21:01.429571+00:00
-- url     : https://prove2.me/submissions/40c465b1-015b-4deb-a0c9-e1c558e67fc7

import Mathlib
import Definitions.hex_c1.hex_8a.Def_pme_quantum_basics
import Definitions.hex_38.hex_4c.Def_OptimalSignalEnsembles_IsEnsemble
import Definitions.hex_65.hex_b9.Def_OptimalSignalEnsembles_holevoChi
import Definitions.hex_41.hex_12.Def_OptimalSignalEnsembles_IsChiOptimal
import Definitions.hex_86.hex_54.Def_OptimalSignalEnsembles_ensembleAverages

set_option linter.unusedSectionVars false
open ProjectiveMeasurementEquilibration OptimalSignalEnsembles
open scoped ComplexOrder
open Matrix

namespace OSEAux

variable {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}

lemma avg_ker {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ) (v : d → ℂ)
    (hv : avgState p ρ *ᵥ v = 0) (k : Fin n) (hk : p k ≠ 0) : ρ k *ᵥ v = 0 := by
  have hpos : ∀ j, 0 ≤ (p j : ℂ) * (star v ⬝ᵥ (ρ j *ᵥ v)) := by
    intro j
    exact mul_nonneg (by exact_mod_cast hens.1 j) ((hens.2.2 j).1.dotProduct_mulVec_nonneg v)
  have hsum : ∑ j, (p j : ℂ) * (star v ⬝ᵥ (ρ j *ᵥ v)) = 0 := by
    have : star v ⬝ᵥ (avgState p ρ *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [← this, avgState, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos j)).1 hsum k (Finset.mem_univ _)
  have hpk : (p k : ℂ) ≠ 0 := by exact_mod_cast hk
  have : star v ⬝ᵥ (ρ k *ᵥ v) = 0 := (mul_eq_zero.1 h0).resolve_left hpk
  exact ((hens.2.2 k).1.dotProduct_mulVec_zero_iff v).1 this

lemma supp_avg {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ) (k : Fin n) (hk : p k ≠ 0) :
    SupportLE (ρ k) (avgState p ρ) := fun v hv => avg_ker hens v hv k hk

/-- the real-valued relative entropy expression -/
noncomputable def relR (ρ σ : Matrix d d ℂ) : ℝ := (ρ * (matrixLog ρ - matrixLog σ)).trace.re

lemma term_eq (p : ℝ) (ρ σ : Matrix d d ℂ) (h : p ≠ 0 → SupportLE ρ σ) :
    (p : EReal) * relEntropy ρ σ = ((p * relR ρ σ : ℝ) : EReal) := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [relEntropy, if_pos (h hp), EReal.coe_mul]; rfl

lemma coe_sum (f : Fin n → ℝ) : ((∑ k, f k : ℝ) : EReal) = ∑ k, (f k : EReal) := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

lemma sum_top {f : Fin n → EReal} (hf : ∀ k, f k ≠ ⊥) (k : Fin n) (hk : f k = ⊤) :
    ∑ j, f j = ⊤ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk]
  apply EReal.top_add_of_ne_bot
  induction (Finset.univ.erase k) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2 ⟨hf a, ih⟩

lemma relEntropy_ne_bot (ρ σ : Matrix d d ℂ) : relEntropy ρ σ ≠ ⊥ := by
  unfold relEntropy; split_ifs <;> simp

lemma term_ne_bot {p : ℝ} (hp : 0 ≤ p) (ρ σ : Matrix d d ℂ) :
    (p : EReal) * relEntropy ρ σ ≠ ⊥ := by
  rcases hp.lt_or_eq with hp | hp
  · unfold relEntropy; split_ifs
    · exact (EReal.coe_mul _ _ ▸ EReal.coe_ne_bot _)
    · rw [EReal.coe_mul_top_of_pos hp]; simp
  · simp [← hp]

lemma trace_lin (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) (L : Matrix d d ℂ) :
    ∑ k, p k * (ρ k * L).trace.re = (avgState p ρ * L).trace.re := by
  rw [avgState, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma sum_relR (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) (σ : Matrix d d ℂ) :
    ∑ k, p k * relR (ρ k) σ =
      holevoChi p ρ + ((avgState p ρ * (matrixLog (avgState p ρ) - matrixLog σ)).trace.re) := by
  have e1 : ∀ k, p k * relR (ρ k) σ = p k * (ρ k * matrixLog (ρ k)).trace.re
      - p k * (ρ k * matrixLog σ).trace.re := by
    intro k; simp only [relR, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; ring
  simp only [e1, Finset.sum_sub_distrib, trace_lin, holevoChi, vonNeumannEntropy,
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

lemma f_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 → b ≠ 0) :
    0 ≤ a * Real.log a - a * Real.log b - (a - b) ∧
      (a * Real.log a - a * Real.log b - (a - b) = 0 → a = b) := by
  rcases ha.lt_or_eq with ha | ha
  · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm (hab ha.ne'))
    have key : a * Real.log a - a * Real.log b - (a - b) = a * ((b / a) - 1 - Real.log (b / a)) := by
      rw [Real.log_div hb'.ne' ha.ne']; field_simp; ring
    rw [key]
    constructor
    · exact mul_nonneg ha.le (by linarith [Real.log_le_sub_one_of_pos (div_pos hb' ha)])
    · intro h
      by_contra hne
      have h1 : b / a ≠ 1 := by
        intro h1; rw [div_eq_one_iff_eq ha.ne'] at h1; exact hne h1.symm
      have := Real.log_lt_sub_one_of_pos (div_pos hb' ha) h1
      have : 0 < a * ((b / a) - 1 - Real.log (b / a)) := mul_pos ha (by linarith)
      linarith
  · subst ha; simp; exact ⟨hb, fun h => h.symm⟩

lemma klein_core {d : Type} [Fintype d] (M : d → d → ℝ) (a b : d → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j = 1) (hcol : ∀ j, ∑ i, M i j = 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hsum : ∑ i, a i = ∑ j, b j)
    (hsupp : ∀ i j, M i j ≠ 0 → a i ≠ 0 → b j ≠ 0) :
    0 ≤ ∑ i, ∑ j, M i j * (a i * Real.log (a i) - a i * Real.log (b j)) ∧
      (∑ i, ∑ j, M i j * (a i * Real.log (a i) - a i * Real.log (b j)) = 0 →
        ∀ i j, M i j ≠ 0 → a i = b j) := by
  have hz : ∑ i, ∑ j, M i j * (a i - b j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => M i j * b j)]
    simp only [← Finset.sum_mul, hrow, hcol, one_mul, hsum, sub_self]
  have hS : ∑ i, ∑ j, M i j * (a i * Real.log (a i) - a i * Real.log (b j)) =
      ∑ i, ∑ j, M i j * (a i * Real.log (a i) - a i * Real.log (b j) - (a i - b j)) := by
    simp only [mul_sub _ (a _ * _ - _) (a _ - b _), Finset.sum_sub_distrib] at *
    rw [hz, sub_zero]
  have hterm : ∀ i j, 0 ≤ M i j * (a i * Real.log (a i) - a i * Real.log (b j) - (a i - b j)) := by
    intro i j
    by_cases h : M i j = 0
    · simp [h]
    · exact mul_nonneg (hM i j) (f_ge _ _ (ha i) (hb j) (hsupp i j h)).1
  rw [hS]
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j, fun h0 i j hij => ?_⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hterm i j)).1
    h0 i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm i j)).1 h1 j (Finset.mem_univ _)
  exact (f_ge _ _ (ha i) (hb j) (hsupp i j hij)).2 ((mul_eq_zero.1 h2).resolve_left hij)
open scoped ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]

lemma spec_eq {A : Matrix d d ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * star (hA.eigenvectorUnitary : Matrix d d ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

lemma spec_self {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star (hA.eigenvectorUnitary : Matrix d d ℂ) := by
  have := spec_eq hA id
  rw [cfc_id ℝ A] at this
  simpa using this

lemma trace_diag_W (a c : d → ℝ) (W : Matrix d d ℂ) :
    (diagonal (fun i => (a i : ℂ)) * W * diagonal (fun j => (c j : ℂ)) * star W).trace.re =
      ∑ i, ∑ j, Complex.normSq (W i j) * (a i * c j) := by
  have h1 : diagonal (fun i => (a i : ℂ)) * W * diagonal (fun j => (c j : ℂ)) =
      Matrix.of (fun i j => (a i : ℂ) * W i j * c j) := by
    ext i j; simp [mul_diagonal, diagonal_mul]
  rw [h1]
  simp only [trace, diag, mul_apply, Matrix.star_apply, Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma trace_conj (U : Matrix d d ℂ) (hU : star U * U = 1) (X : Matrix d d ℂ) :
    (U * X * star U).trace = X.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]


lemma klein (ρ σ : Matrix d d ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hs : SupportLE ρ σ) : 0 ≤ relR ρ σ ∧ (relR ρ σ = 0 → ρ = σ) := by
  set hA := hρ.1.1
  set hB := hσ.1.1
  set U : Matrix d d ℂ := (hA.eigenvectorUnitary : Matrix d d ℂ) with hUdef
  set V : Matrix d d ℂ := (hB.eigenvectorUnitary : Matrix d d ℂ) with hVdef
  set a := hA.eigenvalues
  set b := hB.eigenvalues
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hV1 : star V * V = 1 := Unitary.coe_star_mul_self _
  have hV2 : V * star V = 1 := Unitary.coe_mul_star_self _
  have eρ : ρ = U * diagonal (fun i => (a i : ℂ)) * star U := spec_self hA
  have eσ : σ = V * diagonal (fun i => (b i : ℂ)) * star V := spec_self hB
  have eLρ : matrixLog ρ = U * diagonal (fun i => ((Real.log (a i) : ℝ) : ℂ)) * star U :=
    spec_eq hA Real.log
  have eLσ : matrixLog σ = V * diagonal (fun i => ((Real.log (b i) : ℝ) : ℂ)) * star V :=
    spec_eq hB Real.log
  set W := star U * V with hW
  have hWW : W * star W = 1 := by
    simp only [hW, star_mul, star_star]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV2, Matrix.one_mul, hU1]
  have hWW' : star W * W = 1 := by
    simp only [hW, star_mul, star_star]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hU2, Matrix.one_mul, hV1]
  set M : d → d → ℝ := fun i j => Complex.normSq (W i j) with hM
  have hrow : ∀ i, ∑ j, M i j = 1 := by
    intro i
    have := congrArg (fun X => (X i i).re) hWW
    simp only [mul_apply, Matrix.star_apply, one_apply_eq, Complex.re_sum, Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hM, Complex.normSq_apply, Complex.mul_re]
  have hcol : ∀ j, ∑ i, M i j = 1 := by
    intro j
    have := congrArg (fun X => (X j j).re) hWW'
    simp only [mul_apply, Matrix.star_apply, one_apply_eq, Complex.re_sum, Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hM, Complex.normSq_apply, Complex.mul_re]
  have ha : ∀ i, 0 ≤ a i := hρ.1.eigenvalues_nonneg
  have hb : ∀ i, 0 ≤ b i := hσ.1.eigenvalues_nonneg
  have hsa : ∑ i, a i = 1 := by
    have := hA.trace_eq_sum_eigenvalues
    rw [hρ.2] at this
    have := congrArg Complex.re this
    simpa using this.symm
  have hsb : ∑ i, b i = 1 := by
    have := hB.trace_eq_sum_eigenvalues
    rw [hσ.2] at this
    have := congrArg Complex.re this
    simpa using this.symm
  -- key matrix identities
  have hρV : ρ * V = U * diagonal (fun i => (a i : ℂ)) * W := by
    rw [eρ, hW]; simp only [Matrix.mul_assoc]
  have hσV : σ * V = V * diagonal (fun i => (b i : ℂ)) := by
    rw [eσ]; simp only [Matrix.mul_assoc]; rw [hV1, Matrix.mul_one]
  have hsupp : ∀ i j, M i j ≠ 0 → a i ≠ 0 → b j ≠ 0 := by
    intro i j hMij hai hbj
    apply hMij
    have hv : σ *ᵥ (V *ᵥ Pi.single j 1) = 0 := by
      rw [Matrix.mulVec_mulVec, hσV]
      funext k
      simp [mulVec, dotProduct, mul_diagonal, Pi.single_apply, hbj]
    have hρv := hs _ hv
    rw [Matrix.mulVec_mulVec, hρV] at hρv
    have h2 := congrArg (fun x => (star U *ᵥ x) i) hρv
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU1, Matrix.one_mul, mulVec_zero] at h2
    have h3 : (diagonal (fun i => (a i : ℂ)) * W) i j = 0 := by
      simpa [mulVec, dotProduct, Pi.single_apply] using h2
    rw [diagonal_mul] at h3
    have : W i j = 0 := (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hai)
    simp [hM, this]
  have hR : relR ρ σ = ∑ i, ∑ j, M i j * (a i * Real.log (a i) - a i * Real.log (b j)) := by
    have t1 : (ρ * matrixLog ρ).trace.re = ∑ i, a i * Real.log (a i) := by
      rw [eLρ, eρ]
      have : U * diagonal (fun i => (a i : ℂ)) * star U *
          (U * diagonal (fun i => ((Real.log (a i) : ℝ) : ℂ)) * star U) =
          U * (diagonal (fun i => ((a i * Real.log (a i) : ℝ) : ℂ))) * star U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, ← Matrix.mul_assoc
          (diagonal _) (diagonal _), diagonal_mul_diagonal]
        congr 3; funext i; push_cast; ring
      rw [this, trace_conj U hU1, trace_diagonal, Complex.re_sum]
      simp
    have t2 : (ρ * matrixLog σ).trace.re = ∑ i, ∑ j, M i j * (a i * Real.log (b j)) := by
      rw [← trace_diag_W, eLσ, eρ]
      rw [show U * diagonal (fun i => (a i : ℂ)) * star U *
          (V * diagonal (fun i => ((Real.log (b i) : ℝ) : ℂ)) * star V) =
          U * (diagonal (fun i => (a i : ℂ)) * star U *
          V * diagonal (fun i => ((Real.log (b i) : ℝ) : ℂ)) * star V) by
            simp only [Matrix.mul_assoc], trace_mul_comm U]
      congr 2
      simp only [hW, star_mul, star_star, Matrix.mul_assoc]
    rw [relR, Matrix.mul_sub, trace_sub, Complex.sub_re, t1, t2]
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrow, one_mul]
  have hk := klein_core M a b (fun i j => Complex.normSq_nonneg _) hrow hcol ha hb
    (by rw [hsa, hsb]) hsupp
  rw [hR]
  refine ⟨hk.1, fun h0 => ?_⟩
  have heq := hk.2 h0
  have hcomm : diagonal (fun i => (a i : ℂ)) * W = W * diagonal (fun i => (b i : ℂ)) := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases hz : W i j = 0
    · simp [hz]
    · have : M i j ≠ 0 := by simpa [hM] using hz
      rw [heq i j this]; ring
  have : ρ * V = σ * V := by
    rw [hρV, hσV, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hW, ← Matrix.mul_assoc, hU2,
      Matrix.one_mul]
  calc ρ = ρ * V * star V := by rw [Matrix.mul_assoc, hV2, Matrix.mul_one]
    _ = σ * V * star V := by rw [this]
    _ = σ := by rw [Matrix.mul_assoc, hV2, Matrix.mul_one]

lemma avg_density {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ) : IsDensityMatrix (avgState p ρ) := by
  refine ⟨Matrix.posSemidef_sum _ fun k _ => (hens.2.2 k).1.smul (by exact_mod_cast hens.1 k), ?_⟩
  rw [avgState, Matrix.trace_sum]
  simp only [Matrix.trace_smul, (hens.2.2 _).2, smul_eq_mul, mul_one]
  exact_mod_cast hens.2.1

lemma relEntropy_nonneg (ρ σ : Matrix d d ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    0 ≤ relEntropy ρ σ := by
  unfold relEntropy
  split_ifs with h
  · exact_mod_cast (klein ρ σ hρ hσ h).1
  · exact le_top

lemma relEntropy_eq_zero_iff (ρ σ : Matrix d d ℂ) (hρ : IsDensityMatrix ρ)
    (hσ : IsDensityMatrix σ) : relEntropy ρ σ = 0 ↔ ρ = σ := by
  constructor
  · intro h
    unfold relEntropy at h
    split_ifs at h with hs
    · exact (klein ρ σ hρ hσ hs).2 (by exact_mod_cast h)
    · exact absurd h (by simp)
  · rintro rfl
    rw [relEntropy, if_pos (show SupportLE ρ ρ from fun v hv => hv), sub_self, Matrix.mul_zero]; simp

theorem donald {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ) (σ : Matrix d d ℂ) :
    ∑ k, (p k : EReal) * relEntropy (ρ k) σ =
      (holevoChi p ρ : EReal) + relEntropy (avgState p ρ) σ := by
  by_cases hs : SupportLE (avgState p ρ) σ
  · have : ∀ k, (p k : EReal) * relEntropy (ρ k) σ = ((p k * relR (ρ k) σ : ℝ) : EReal) :=
      fun k => term_eq _ _ _ (fun hk v hv => avg_ker hens v (hs v hv) k hk)
    rw [Finset.sum_congr rfl (fun k _ => this k), ← coe_sum, sum_relR, relEntropy, if_pos hs,
      EReal.coe_add]
  · rw [relEntropy, if_neg hs, EReal.coe_add_top]
    obtain ⟨v, hv1, hv2⟩ : ∃ v, σ *ᵥ v = 0 ∧ avgState p ρ *ᵥ v ≠ 0 := by
      by_contra h; push Not at h; exact hs h
    obtain ⟨k, hk⟩ : ∃ k, p k ≠ 0 ∧ ρ k *ᵥ v ≠ 0 := by
      by_contra h; push Not at h
      apply hv2
      rw [avgState, Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : p j = 0
      · simp [hj]
      · rw [Matrix.smul_mulVec, h j hj, smul_zero]
    refine sum_top (fun j => term_ne_bot (hens.1 j) _ _) k ?_
    have hpk : 0 < p k := lt_of_le_of_ne (hens.1 k) (Ne.symm hk.1)
    have hns : ¬ SupportLE (ρ k) σ := fun h => hk.2 (h v hv1)
    rw [relEntropy, if_neg hns, EReal.coe_mul_top_of_pos hpk]

lemma chi_le {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ) (σ : Matrix d d ℂ) (hσ : IsDensityMatrix σ) :
    (holevoChi p ρ : EReal) ≤ ∑ k, (p k : EReal) * relEntropy (ρ k) σ ∧
      ((holevoChi p ρ : EReal) = ∑ k, (p k : EReal) * relEntropy (ρ k) σ ↔
        σ = avgState p ρ) := by
  rw [donald hens σ]
  have h0 := relEntropy_nonneg _ _ (avg_density hens) hσ
  refine ⟨le_add_of_nonneg_right h0, ?_⟩
  rw [eq_comm (a := σ), ← relEntropy_eq_zero_iff _ _ (avg_density hens) hσ]
  constructor
  · intro h
    have hne : relEntropy (avgState p ρ) σ ≠ ⊤ := by
      intro ht; rw [ht, EReal.coe_add_top] at h; exact EReal.coe_ne_top _ h
    lift relEntropy (avgState p ρ) σ to ℝ using ⟨hne, relEntropy_ne_bot _ _⟩ with r
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at h
    exact_mod_cast (by linarith : r = 0)
  · intro h; rw [h, add_zero]

end OSEAux

open OSEAux

namespace OSEAux2
open OSEAux
variable {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}

lemma supp_mix (A B : Matrix d d ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) (c t : ℝ)
    (hc : 0 < c) (ht : 0 ≤ t) : SupportLE A ((c : ℂ) • A + (t : ℂ) • B) := by
  intro v hv
  have h0 : star v ⬝ᵥ (((c : ℂ) • A + (t : ℂ) • B) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h0
  have h1 : 0 ≤ (c : ℂ) * (star v ⬝ᵥ (A *ᵥ v)) :=
    mul_nonneg (by exact_mod_cast hc.le) (hA.dotProduct_mulVec_nonneg v)
  have h2 : 0 ≤ (t : ℂ) * (star v ⬝ᵥ (B *ᵥ v)) :=
    mul_nonneg (by exact_mod_cast ht) (hB.dotProduct_mulVec_nonneg v)
  have h3 : (c : ℂ) * (star v ⬝ᵥ (A *ᵥ v)) = 0 := le_antisymm (by
    calc _ = -((t : ℂ) * (star v ⬝ᵥ (B *ᵥ v))) := eq_neg_of_add_eq_zero_left h0
      _ ≤ 0 := neg_nonpos.2 h2) h1
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  exact (hA.dotProduct_mulVec_zero_iff v).1 ((mul_eq_zero.1 h3).resolve_left hc')

lemma chi_real (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) :
    holevoChi p ρ = ∑ k, p k * relR (ρ k) (avgState p ρ) := by
  rw [sum_relR]; simp

end OSEAux2
open OSEAux2

namespace OSEAux3
open OSEAux
open scoped Matrix.Norms.L2Operator MatrixOrder
variable {d : Type} [Fintype d] [DecidableEq d]

lemma contOn_spec (B : Matrix d d ℂ) (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ B) :=
  (Matrix.finite_real_spectrum (A := B)).continuousOn g

lemma cfc_log_comp (B : Matrix d d ℂ) (hB : B.IsHermitian) (h : ℝ → ℝ) :
    matrixLog (cfc h B) = cfc (fun x => Real.log (h x)) B := by
  have h1 : ContinuousOn Real.log (h '' spectrum ℝ B) :=
    ((Matrix.finite_real_spectrum (A := B)).image h).continuousOn _
  exact (cfc_comp' Real.log h B h1 (contOn_spec B h) hB.isSelfAdjoint).symm

lemma cfc_affine (B : Matrix d d ℂ) (hB : B.IsHermitian) (c e : ℝ) :
    cfc (fun x : ℝ => c * x + e) B = (c : ℂ) • B + (e : ℂ) • 1 := by
  have hB' : IsSelfAdjoint B := hB.isSelfAdjoint
  rw [cfc_add_const e (fun x => c * x) B, cfc_const_mul c (fun x => x) B, cfc_id' ℝ B]
  simp [Algebra.algebraMap_eq_smul_one]

lemma tr_gen (U V : Matrix d d ℂ) (hU1 : star U * U = 1) (a c : d → ℝ) :
    (U * diagonal (fun i => (a i : ℂ)) * star U *
      (V * diagonal (fun i => (c i : ℂ)) * star V)).trace.re =
      ∑ i, ∑ j, Complex.normSq ((star U * V) i j) * (a i * c j) := by
  rw [← trace_diag_W]
  rw [show U * diagonal (fun i => (a i : ℂ)) * star U *
      (V * diagonal (fun i => (c i : ℂ)) * star V) =
      U * (diagonal (fun i => (a i : ℂ)) * star U *
      V * diagonal (fun i => (c i : ℂ)) * star V) by
        simp only [Matrix.mul_assoc], trace_mul_comm U]
  congr 2
  simp only [star_mul, star_star, Matrix.mul_assoc]

lemma tr_cfc {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (A * cfc f B).trace.re = ∑ i, ∑ j,
      Complex.normSq ((star (hA.eigenvectorUnitary : Matrix d d ℂ) *
        (hB.eigenvectorUnitary : Matrix d d ℂ)) i j) * (hA.eigenvalues i * f (hB.eigenvalues j)) := by
  rw [spec_eq hB f]
  conv_lhs => rw [spec_self hA]
  exact tr_gen _ _ (Unitary.coe_star_mul_self _) _ _

lemma supp_iff {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    SupportLE A B ↔ ∀ i j, hB.eigenvalues j = 0 →
      (hA.eigenvalues i : ℂ) * (star (hA.eigenvectorUnitary : Matrix d d ℂ) *
        (hB.eigenvectorUnitary : Matrix d d ℂ)) i j = 0 := by
  set U : Matrix d d ℂ := (hA.eigenvectorUnitary : Matrix d d ℂ) with hUdef
  set V : Matrix d d ℂ := (hB.eigenvectorUnitary : Matrix d d ℂ) with hVdef
  set a := hA.eigenvalues
  set b := hB.eigenvalues
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hV1 : star V * V = 1 := Unitary.coe_star_mul_self _
  have hV2 : V * star V = 1 := Unitary.coe_mul_star_self _
  have eρ : A = U * diagonal (fun i => (a i : ℂ)) * star U := spec_self hA
  have eσ : B = V * diagonal (fun i => (b i : ℂ)) * star V := spec_self hB
  have hρV : A * V = U * (diagonal (fun i => (a i : ℂ)) * (star U * V)) := by
    rw [eρ]; simp only [Matrix.mul_assoc]
  have hσV : B * V = V * diagonal (fun i => (b i : ℂ)) := by
    rw [eσ]; simp only [Matrix.mul_assoc]; rw [hV1, Matrix.mul_one]
  constructor
  · intro hs i j hbj
    have hv : B *ᵥ (V *ᵥ Pi.single j 1) = 0 := by
      rw [Matrix.mulVec_mulVec, hσV]
      funext k
      simp [mulVec, dotProduct, mul_diagonal, Pi.single_apply, hbj]
    have hρv := hs _ hv
    rw [Matrix.mulVec_mulVec, hρV] at hρv
    have h2 := congrArg (fun x => (star U *ᵥ x) i) hρv
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU1, Matrix.one_mul, mulVec_zero] at h2
    have h3 : (diagonal (fun i => (a i : ℂ)) * (star U * V)) i j = 0 := by
      simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_assoc] using h2
    rwa [diagonal_mul] at h3
  · intro h v hv
    set w := star V *ᵥ v with hw
    have hvw : v = V *ᵥ w := by rw [hw, mulVec_mulVec, hV2, one_mulVec]
    have hVB : star V * B = diagonal (fun i => (b i : ℂ)) * star V := by
      rw [eσ]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star V) V, hV1, Matrix.one_mul]
    have h0 : diagonal (fun i => (b i : ℂ)) *ᵥ w = 0 := by
      rw [hw, mulVec_mulVec, ← hVB, ← mulVec_mulVec, hv, mulVec_zero]
    have hbw : ∀ j, (b j : ℂ) * w j = 0 := by
      intro j
      have := congrFun h0 j
      simpa [mulVec_diagonal] using this
    rw [hvw, mulVec_mulVec, hρV, ← mulVec_mulVec]
    have hz : (diagonal (fun i => (a i : ℂ)) * (star U * V)) *ᵥ w = 0 := by
      funext i
      simp only [mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [diagonal_mul]
      by_cases hbj : b j = 0
      · rw [h i j hbj, zero_mul]
      · have : w j = 0 := (mul_eq_zero.1 (hbw j)).resolve_left (by exact_mod_cast hbj)
        rw [this, mul_zero]
    rw [hz, mulVec_zero]

lemma row_sum (U V : Matrix d d ℂ) (hU1 : star U * U = 1) (hV2 : V * star V = 1) (i : d) :
    ∑ j, Complex.normSq ((star U * V) i j) = 1 := by
  set W := star U * V
  have hWW : W * star W = 1 := by
    simp only [W, star_mul, star_star]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV2, Matrix.one_mul, hU1]
  have := congrArg (fun X => (X i i).re) hWW
  simp only [mul_apply, Matrix.star_apply, one_apply_eq, Complex.re_sum, Complex.one_re] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.normSq_apply, Complex.mul_re]

end OSEAux3
open OSEAux3

namespace OSEAux4
open OSEAux OSEAux2 OSEAux3
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d : Type} [Fintype d] [DecidableEq d]

lemma tr_psd_nonneg (P X : Matrix d d ℂ) (hP : P.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (P * X).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have h := (hX.mul_mul_conjTranspose_same B).trace_nonneg
  rw [← Matrix.mul_assoc]
  rw [Matrix.star_eq_conjTranspose]
  exact (Complex.nonneg_iff.1 h).1

lemma log_tr_mono (ρ0 Y X : Matrix d d ℂ) (hρ0 : ρ0.PosSemidef) (hYX : Y ≤ X) (hY : Y.PosDef) :
    (ρ0 * matrixLog Y).trace.re ≤ (ρ0 * matrixLog X).trace.re := by
  have h := CFC.log_le_log hYX hY.isStrictlyPositive
  have hpsd : (matrixLog X - matrixLog Y).PosSemidef := Matrix.le_iff.1 h
  have := tr_psd_nonneg ρ0 _ hρ0 hpsd
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at this
  linarith

lemma shift (ρ0 R : Matrix d d ℂ) (h0 : ρ0.PosSemidef) (hR : R.PosSemidef) (hs : SupportLE ρ0 R)
    (δ : ℝ) (hδ : 0 < δ) :
    (ρ0 * matrixLog R).trace.re ≤ (ρ0 * matrixLog (R + (δ : ℂ) • 1)).trace.re := by
  have e1 : R + (δ : ℂ) • 1 = cfc (fun x : ℝ => 1 * x + δ) R := by
    rw [cfc_affine R hR.1 1 δ]; simp
  have hsupp := (supp_iff h0.1 hR.1).1 hs
  rw [e1, cfc_log_comp R hR.1]
  unfold matrixLog
  rw [tr_cfc h0.1 hR.1, tr_cfc h0.1 hR.1]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  set W := star (h0.1.eigenvectorUnitary : Matrix d d ℂ) * (hR.1.eigenvectorUnitary : Matrix d d ℂ)
  by_cases hW : W i j = 0
  · simp [hW]
  by_cases ha : h0.1.eigenvalues i = 0
  · simp [ha]
  have hc : hR.1.eigenvalues j ≠ 0 := by
    intro hc
    have := hsupp i j hc
    rcases mul_eq_zero.1 this with h | h
    · exact ha (by exact_mod_cast h)
    · exact hW h
  have hc' : 0 < hR.1.eigenvalues j := lt_of_le_of_ne (hR.eigenvalues_nonneg j) (Ne.symm hc)
  have ha' : 0 ≤ h0.1.eigenvalues i := h0.eigenvalues_nonneg i
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Complex.normSq_nonneg _) ha')
  exact Real.log_le_log hc' (by linarith)

lemma le_one (ρ0 : Matrix d d ℂ) (h0 : IsDensityMatrix ρ0) : (1 - ρ0).PosSemidef := by
  have hA := h0.1.1
  have e1 : 1 - ρ0 = cfc (fun x : ℝ => (-1) * x + 1) ρ0 := by
    rw [cfc_affine ρ0 hA (-1) 1]; simp; abel
  rw [e1, spec_eq hA]
  have hsa : ∑ i, hA.eigenvalues i = 1 := by
    have := hA.trace_eq_sum_eigenvalues
    rw [h0.2] at this
    have := congrArg Complex.re this
    simpa using this.symm
  have hle : ∀ i, hA.eigenvalues i ≤ 1 := by
    intro i
    rw [← hsa]
    exact Finset.single_le_sum (fun j _ => h0.1.eigenvalues_nonneg j) (Finset.mem_univ i)
  rw [Matrix.star_eq_conjTranspose]
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro i
  have := hle i
  simp only [Pi.zero_apply]
  exact_mod_cast (by linarith : (0:ℝ) ≤ (-1) * hA.eigenvalues i + 1)

lemma tr_self_log (ρ0 : Matrix d d ℂ) (hA : ρ0.IsHermitian) :
    (ρ0 * matrixLog ρ0).trace.re = ∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) := by
  unfold matrixLog
  rw [tr_cfc hA hA, Unitary.coe_star_mul_self]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Matrix.one_apply, Ne.symm hj]
  · simp

lemma lower (ρ0 ρs : Matrix d d ℂ) (h0 : IsDensityMatrix ρ0) (hs : IsDensityMatrix ρs)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∑ i, h0.1.1.eigenvalues i * Real.log (h0.1.1.eigenvalues i) -
      ∑ i, ∑ j, Complex.normSq ((star (h0.1.1.eigenvectorUnitary : Matrix d d ℂ) *
        (hs.1.1.eigenvectorUnitary : Matrix d d ℂ)) i j) *
          (h0.1.1.eigenvalues i * Real.log ((1 - η) * hs.1.1.eigenvalues j + 2 * η)) ≤
      relR ρ0 (((1 - η : ℝ) : ℂ) • ρs + ((η : ℝ) : ℂ) • ρ0) := by
  set ρ' := ((1 - η : ℝ) : ℂ) • ρs + ((η : ℝ) : ℂ) • ρ0 with hρ'
  have hpsd : ρ'.PosSemidef :=
    (hs.1.smul (by exact_mod_cast (by linarith : (0:ℝ) ≤ 1 - η))).add
      (h0.1.smul (by exact_mod_cast hη0.le))
  have hsupp' : SupportLE ρ0 ρ' := by
    rw [hρ', add_comm]; exact supp_mix _ _ h0.1 hs.1 _ _ hη0 (by linarith)
  have s1 := shift ρ0 ρ' h0.1 hpsd hsupp' η hη0
  set X := ((1 - η : ℝ) : ℂ) • ρs + ((2 * η : ℝ) : ℂ) • 1 with hX
  have hYX : ρ' + ((η : ℝ) : ℂ) • 1 ≤ X := by
    rw [Matrix.le_iff]
    have : X - (ρ' + ((η : ℝ) : ℂ) • 1) = ((η : ℝ) : ℂ) • (1 - ρ0) := by
      rw [hX, hρ', smul_sub]; push_cast; module
    rw [this]
    exact (le_one ρ0 h0).smul (by exact_mod_cast hη0.le)
  have hYpd : (ρ' + ((η : ℝ) : ℂ) • 1).PosDef :=
    Matrix.PosDef.posSemidef_add hpsd (PosDef.one.smul (by exact_mod_cast hη0))
  have s2 := log_tr_mono ρ0 _ _ h0.1 hYX hYpd
  have eX : X = cfc (fun x : ℝ => (1 - η) * x + 2 * η) ρs := by
    rw [cfc_affine ρs hs.1.1, hX]
  have s3 : (ρ0 * matrixLog X).trace.re = ∑ i, ∑ j,
      Complex.normSq ((star (h0.1.1.eigenvectorUnitary : Matrix d d ℂ) *
        (hs.1.1.eigenvectorUnitary : Matrix d d ℂ)) i j) *
          (h0.1.1.eigenvalues i * Real.log ((1 - η) * hs.1.1.eigenvalues j + 2 * η)) := by
    rw [eX, cfc_log_comp ρs hs.1.1, tr_cfc h0.1.1 hs.1.1]
  have t1 := tr_self_log ρ0 h0.1.1
  have hr : relR ρ0 ρ' = (ρ0 * matrixLog ρ0).trace.re - (ρ0 * matrixLog ρ').trace.re := by
    rw [relR, Matrix.mul_sub, trace_sub, Complex.sub_re]
  rw [hr]
  linarith

end OSEAux4
open OSEAux4

namespace OSEAux5
open OSEAux OSEAux2 OSEAux3 OSEAux4
open Filter Topology
variable {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}

lemma ens_cons {A : Set (Matrix d d ℂ)} {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble A p ρ) (ρ₀ : Matrix d d ℂ) (hρ₀ : ρ₀ ∈ A) (η : ℝ) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) :
    IsEnsemble A (Fin.cons η (fun k => (1 - η) * p k) : Fin (n + 1) → ℝ)
      (Fin.cons ρ₀ ρ : Fin (n + 1) → Matrix d d ℂ) := by
  refine ⟨fun k => ?_, ?_, fun k => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) k
    · simpa using hη
    · simpa using mul_nonneg (sub_nonneg.2 hη1) (hens.1 j)
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, hens.2.1]
    ring
  · refine Fin.cases ?_ (fun j => ?_) k
    · simpa using hρ₀
    · simpa using hens.2.2 j

lemma delta_real {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ)
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsDensityMatrix ρ₀) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    η * (relR ρ₀ (((1 - η : ℝ) : ℂ) • avgState p ρ + ((η : ℝ) : ℂ) • ρ₀) - holevoChi p ρ) ≤
      holevoChi (Fin.cons η (fun k => (1 - η) * p k) : Fin (n + 1) → ℝ)
          (Fin.cons ρ₀ ρ : Fin (n + 1) → Matrix d d ℂ) - holevoChi p ρ := by
  set p' : Fin (n + 1) → ℝ := Fin.cons η (fun k => (1 - η) * p k) with hp'
  set ρ' : Fin (n + 1) → Matrix d d ℂ := Fin.cons ρ₀ ρ with hρ'
  set σ' := ((1 - η : ℝ) : ℂ) • avgState p ρ + ((η : ℝ) : ℂ) • ρ₀ with hσ'
  have havg : avgState p' ρ' = σ' := by
    rw [avgState, Fin.sum_univ_succ, hσ', avgState, Finset.smul_sum, add_comm]
    simp only [hp', hρ', Fin.cons_zero, Fin.cons_succ, smul_smul]
    push_cast; rfl
  have hens' : IsEnsemble {σ | IsDensityMatrix σ} p' ρ' := ens_cons hens ρ₀ hρ₀ η hη0.le hη1
  have hχ' : holevoChi p' ρ' = η * relR ρ₀ σ' + (1 - η) * ∑ k, p k * relR (ρ k) σ' := by
    rw [chi_real, Fin.sum_univ_succ, havg, Finset.mul_sum]
    simp only [hp', hρ', Fin.cons_zero, Fin.cons_succ, mul_assoc]
  have hsum := sum_relR p ρ σ'
  have hR : 0 ≤ (1 - η) * relR (avgState p ρ) σ' := by
    rcases (sub_nonneg.2 hη1).lt_or_eq with h | h
    · refine mul_nonneg h.le (klein _ _ (avg_density hens) ?_ ?_).1
      · rw [← havg]; exact avg_density hens'
      · exact supp_mix _ _ (avg_density hens).1 hρ₀.1 _ _ h hη0.le
    · rw [← h, zero_mul]
  rw [hχ', hsum]
  unfold relR at *
  nlinarith

lemma eig_sum' {ρ0 : Matrix d d ℂ} (hA : ρ0.IsHermitian) (ht : ρ0.trace = 1) :
    ∑ i, hA.eigenvalues i = 1 := by
  have := hA.trace_eq_sum_eigenvalues
  rw [ht] at this
  have := congrArg Complex.re this
  simpa using this.symm

lemma eig_sum (ρ0 : Matrix d d ℂ) (h0 : IsDensityMatrix ρ0) :
    ∑ i, h0.1.1.eigenvalues i = 1 := eig_sum' h0.1.1 h0.2

lemma eig_le_one (ρ0 : Matrix d d ℂ) (h0 : IsDensityMatrix ρ0) (i : d) :
    h0.1.1.eigenvalues i ≤ 1 := by
  rw [← eig_sum ρ0 h0]
  exact Finset.single_le_sum (fun j _ => h0.1.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- the key step: if `D(ρ₀‖ρs) > c` then some mixture has `relR > c`. -/
lemma exists_eta (ρ0 ρs : Matrix d d ℂ) (h0 : IsDensityMatrix ρ0) (hs : IsDensityMatrix ρs)
    (c : ℝ) (hc : (c : EReal) < relEntropy ρ0 ρs) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ c < relR ρ0 (((1 - η : ℝ) : ℂ) • ρs + ((η : ℝ) : ℂ) • ρ0) := by
  set U := (h0.1.1.eigenvectorUnitary : Matrix d d ℂ)
  set V := (hs.1.1.eigenvectorUnitary : Matrix d d ℂ)
  set a := h0.1.1.eigenvalues
  set b := hs.1.1.eigenvalues
  set N : d → d → ℝ := fun i j => Complex.normSq ((star U * V) i j) with hN
  have hrow : ∀ i, ∑ j, N i j = 1 := fun i =>
    row_sum U V (Unitary.coe_star_mul_self _) (Unitary.coe_mul_star_self _) i
  have ha0 : ∀ i, 0 ≤ a i := h0.1.eigenvalues_nonneg
  have hb0 : ∀ j, 0 ≤ b j := hs.1.eigenvalues_nonneg
  have hb1 : ∀ j, b j ≤ 1 := eig_le_one ρs hs
  have hsa : ∑ i, a i = 1 := eig_sum ρ0 h0
  have hN0 : ∀ i j, 0 ≤ N i j := fun i j => Complex.normSq_nonneg _
  set g : ℝ → ℝ := fun η => ∑ i, a i * Real.log (a i) -
      ∑ i, ∑ j, N i j * (a i * Real.log ((1 - η) * b j + 2 * η)) with hg
  have hlow : ∀ η, 0 < η → η ≤ 1 → g η ≤ relR ρ0 (((1 - η : ℝ) : ℂ) • ρs + ((η : ℝ) : ℂ) • ρ0) :=
    fun η h1 h2 => lower ρ0 ρs h0 hs η h1 h2
  suffices ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ c < g η by
    obtain ⟨η, h1, h2, h3⟩ := this
    exact ⟨η, h1, h2, lt_of_lt_of_le h3 (hlow η h1 h2)⟩
  by_cases hsupp : SupportLE ρ0 ρs
  · have hD : relEntropy ρ0 ρs = ((∑ i, a i * Real.log (a i) -
        ∑ i, ∑ j, N i j * (a i * Real.log (b j)) : ℝ) : EReal) := by
      rw [relEntropy, if_pos hsupp, Matrix.mul_sub, trace_sub, Complex.sub_re,
        tr_self_log ρ0 h0.1.1]
      unfold matrixLog
      rw [tr_cfc h0.1.1 hs.1.1]
    rw [hD, EReal.coe_lt_coe_iff] at hc
    have hz := (supp_iff h0.1.1 hs.1.1).1 hsupp
    have ht : Tendsto g (𝓝[>] 0) (𝓝 (∑ i, a i * Real.log (a i) -
        ∑ i, ∑ j, N i j * (a i * Real.log (b j)))) := by
      apply tendsto_const_nhds.sub
      apply tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
      by_cases hbj : b j = 0
      · have h' := hz i j hbj
        rcases mul_eq_zero.1 h' with h | h
        · have : a i = 0 := by exact_mod_cast h
          simp only [this, zero_mul, mul_zero]; exact tendsto_const_nhds
        · have : N i j = 0 := by
            change Complex.normSq ((star U * V) i j) = 0
            rw [show (star U * V) i j = 0 from h, map_zero]
          simp only [this, zero_mul]; exact tendsto_const_nhds
      · apply Tendsto.const_mul; apply Tendsto.const_mul
        apply tendsto_nhdsWithin_of_tendsto_nhds
        have hcont : ContinuousAt (fun η : ℝ => Real.log ((1 - η) * b j + 2 * η)) 0 := by
          apply ContinuousAt.log (by fun_prop)
          simpa using hbj
        simpa using hcont.tendsto
    have hev : ∀ᶠ η in 𝓝[>] (0:ℝ), c < g η := ht.eventually (lt_mem_nhds hc)
    have hev2 : ∀ᶠ η in 𝓝[>] (0:ℝ), η < 1 :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually (gt_mem_nhds (by norm_num))
    have hev3 : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
    obtain ⟨η, h1, h2, h3⟩ := (hev.and (hev2.and hev3)).exists
    exact ⟨η, h3, h2.le, h1⟩
  · obtain ⟨i, j, hbj, hW⟩ : ∃ i j, b j = 0 ∧ (a i : ℂ) * (star U * V) i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hsupp ((supp_iff h0.1.1 hs.1.1).2 h)
    have hai : a i ≠ 0 := fun h => hW (by simp [h])
    have hWij : (star U * V) i j ≠ 0 := fun h => hW (by simp [h])
    set κ := N i j * a i with hκ
    have hκpos : 0 < κ := mul_pos (Complex.normSq_pos.2 hWij) (lt_of_le_of_ne (ha0 i) (Ne.symm hai))
    have hbound : ∀ η, 0 < η → η ≤ 1 / 2 →
        ∑ i, a i * Real.log (a i) - Real.log 2 - κ * Real.log η ≤ g η := by
      intro η h1 h2
      have hterm : ∀ k l, N k l * (a k * Real.log ((1 - η) * b l + 2 * η)) ≤
          N k l * a k * Real.log 2 + (if k = i ∧ l = j then κ * Real.log η else 0) := by
        intro k l
        have hpos : 0 < (1 - η) * b l + 2 * η := by nlinarith [hb0 l]
        have hle2 : (1 - η) * b l + 2 * η ≤ 2 := by nlinarith [hb1 l, hb0 l]
        have hNa : 0 ≤ N k l * a k := mul_nonneg (hN0 k l) (ha0 k)
        split_ifs with hkl
        · obtain ⟨rfl, rfl⟩ := hkl
          rw [hbj, mul_zero, zero_add, hκ, Real.log_mul (by norm_num) h1.ne']
          nlinarith
        · rw [add_zero, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle2) hNa
      have hsum : ∑ k, ∑ l, N k l * (a k * Real.log ((1 - η) * b l + 2 * η)) ≤
          Real.log 2 + κ * Real.log η := by
        calc _ ≤ ∑ k, ∑ l, (N k l * a k * Real.log 2 +
              (if k = i ∧ l = j then κ * Real.log η else 0)) :=
              Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l
          _ = Real.log 2 + κ * Real.log η := by
              simp only [Finset.sum_add_distrib]
              have e1 : ∑ k, ∑ l, N k l * a k * Real.log 2 = Real.log 2 := by
                simp only [← Finset.sum_mul, hrow, one_mul, hsa]
              have e2 : ∑ k, ∑ l, (if k = i ∧ l = j then κ * Real.log η else 0) =
                  κ * Real.log η := by
                simp only [ite_and]
                simp
              rw [e1, e2]
      simp only [hg]
      linarith
    set K := c - ∑ i, a i * Real.log (a i) + Real.log 2
    set η := min (1 / 2) (Real.exp (-(|K| + 1) / κ))
    have hη0 : 0 < η := lt_min (by norm_num) (Real.exp_pos _)
    have hη2 : η ≤ 1 / 2 := min_le_left _ _
    have hlog : Real.log η ≤ -(|K| + 1) / κ := by
      calc Real.log η ≤ Real.log (Real.exp (-(|K| + 1) / κ)) :=
            Real.log_le_log hη0 (min_le_right _ _)
        _ = _ := Real.log_exp _
    have : κ * Real.log η ≤ -(|K| + 1) := by
      have := mul_le_mul_of_nonneg_left hlog hκpos.le
      rwa [mul_div_cancel₀ _ hκpos.ne'] at this
    refine ⟨η, hη0, by linarith, ?_⟩
    have := hbound η hη0 hη2
    have := le_abs_self K
    linarith

end OSEAux5
open OSEAux5

namespace OSEAux6
open OSEAux OSEAux2 OSEAux5
variable {d : Type} [Fintype d] [DecidableEq d]

theorem maxdist {A : Set (Matrix d d ℂ)} (hA : ∀ σ ∈ A, IsDensityMatrix σ) {n : ℕ}
    {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ} (hopt : IsChiOptimal A p ρ) :
    ∀ ρ₀ ∈ A, relEntropy ρ₀ (avgState p ρ) ≤ chiStar A := by
  intro ρ₀ h0A
  obtain ⟨hens, hχ⟩ := hopt
  have hensD : IsEnsemble {σ | IsDensityMatrix σ} p ρ :=
    ⟨hens.1, hens.2.1, fun k => hA _ (hens.2.2 k)⟩
  rw [← hχ]
  by_contra hlt
  push Not at hlt
  obtain ⟨η, h1, h2, h3⟩ := exists_eta ρ₀ (avgState p ρ) (hA _ h0A) (avg_density hensD) _ hlt
  have hd := delta_real hensD ρ₀ (hA _ h0A) η h1 h2
  have hle : (holevoChi (Fin.cons η (fun k => (1 - η) * p k) : Fin (n + 1) → ℝ)
      (Fin.cons ρ₀ ρ : Fin (n + 1) → Matrix d d ℂ) : EReal) ≤ chiStar A :=
    le_iSup_of_le (n + 1) (le_iSup_of_le _ (le_iSup_of_le _
      (le_iSup_of_le (ens_cons hens ρ₀ h0A η h1.le h2) le_rfl)))
  rw [← hχ, EReal.coe_le_coe_iff] at hle
  have : 0 < η * (relR ρ₀ (((1 - η : ℝ) : ℂ) • avgState p ρ + ((η : ℝ) : ℂ) • ρ₀) -
      holevoChi p ρ) := mul_pos h1 (by linarith)
  linarith

theorem eqdist {A : Set (Matrix d d ℂ)} (hA : ∀ σ ∈ A, IsDensityMatrix σ) {n : ℕ}
    {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ} (hopt : IsChiOptimal A p ρ) (k : Fin n)
    (hk : p k ≠ 0) : relEntropy (ρ k) (avgState p ρ) = chiStar A := by
  have hmax := maxdist hA hopt
  obtain ⟨hens, hχ⟩ := hopt
  have hensD : IsEnsemble {σ | IsDensityMatrix σ} p ρ :=
    ⟨hens.1, hens.2.1, fun k => hA _ (hens.2.2 k)⟩
  have hD : ∀ j, p j ≠ 0 → relEntropy (ρ j) (avgState p ρ) = (relR (ρ j) (avgState p ρ) : EReal) :=
    fun j hj => by rw [relEntropy, if_pos (supp_avg hensD j hj)]; rfl
  have hle : ∀ j, p j ≠ 0 → relR (ρ j) (avgState p ρ) ≤ holevoChi p ρ := by
    intro j hj
    have := hmax (ρ j) (hens.2.2 j)
    rwa [hD j hj, ← hχ, EReal.coe_le_coe_iff] at this
  have hreal := chi_real p ρ
  have hterm : ∀ j, 0 ≤ p j * (holevoChi p ρ - relR (ρ j) (avgState p ρ)) := by
    intro j
    by_cases hj : p j = 0
    · simp [hj]
    · exact mul_nonneg (hens.1 j) (by linarith [hle j hj])
  have hsum0 : ∑ j, p j * (holevoChi p ρ - relR (ρ j) (avgState p ρ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hens.2.1, one_mul]
    rw [← hreal, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm j)).1 hsum0 k (Finset.mem_univ _)
  have h2 : holevoChi p ρ - relR (ρ k) (avgState p ρ) = 0 := (mul_eq_zero.1 this).resolve_left hk
  rw [hD k hk, ← hχ]
  congr 1
  linarith

lemma wavg_le {n : ℕ} (p : Fin n → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (x : Fin n → EReal) (hx : ∀ k, x k ≠ ⊥) (B : EReal) (hB : ∀ k, x k ≤ B) :
    ∑ k, (p k : EReal) * x k ≤ B := by
  induction B using EReal.rec with
  | bot =>
    exfalso
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hs
      · exact h
    exact hx ⟨0, hn⟩ (le_bot_iff.1 (hB ⟨0, hn⟩))
  | top => exact le_top
  | coe β =>
    have : ∀ k, ∃ r : ℝ, x k = r := by
      intro k
      have h1 := hx k
      have h2 : x k ≠ ⊤ := fun h => by have := hB k; rw [h] at this; simp at this
      exact ⟨(x k).toReal, (EReal.coe_toReal h2 h1).symm⟩
    choose r hr using this
    simp only [hr, ← EReal.coe_mul]
    rw [← coe_sum, EReal.coe_le_coe_iff]
    have hrb : ∀ k, r k ≤ β := fun k => by have := hB k; rwa [hr k, EReal.coe_le_coe_iff] at this
    calc ∑ k, p k * r k ≤ ∑ k, p k * β :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrb k) (hp k)
      _ = β := by rw [← Finset.sum_mul, hs, one_mul]

theorem chiStar_le {A : Set (Matrix d d ℂ)} (hA : ∀ σ ∈ A, IsDensityMatrix σ) {n : ℕ}
    {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ} (hopt : IsChiOptimal A p ρ)
    (σ : Matrix d d ℂ) (hσ : IsDensityMatrix σ) :
    chiStar A ≤ ⨆ ρ₀ ∈ A, relEntropy ρ₀ σ := by
  obtain ⟨hens, hχ⟩ := hopt
  have hensD : IsEnsemble {σ | IsDensityMatrix σ} p ρ :=
    ⟨hens.1, hens.2.1, fun k => hA _ (hens.2.2 k)⟩
  rw [← hχ]
  refine le_trans (chi_le hensD σ hσ).1 ?_
  exact wavg_le p hens.1 hens.2.1 _ (fun k => relEntropy_ne_bot _ _) _
    (fun k => le_iSup₂_of_le (ρ k) (hens.2.2 k) le_rfl)

end OSEAux6
open OSEAux6

theorem solution {d : Type} [Fintype d] [DecidableEq d] (A : Set (Matrix d d ℂ))
    (hA : ∀ σ ∈ A, IsDensityMatrix σ) {n : ℕ} (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ)
    (hopt : IsChiOptimal A p ρ) :
    chiStar A = (⨅ σ ∈ ensembleAverages A, ⨆ ρ₀ ∈ A, relEntropy ρ₀ σ) ∧
      (avgState p ρ ∈ ensembleAverages A ∧
        (⨆ ρ₀ ∈ A, relEntropy ρ₀ (avgState p ρ)) = chiStar A) ∧
      (∃ ρ₀ ∈ A, relEntropy ρ₀ (avgState p ρ) = chiStar A) ∧
      chiStar A =
        (⨅ σ ∈ {σ : Matrix d d ℂ | IsDensityMatrix σ}, ⨆ ρ₀ ∈ A, relEntropy ρ₀ σ) := by
  have hens := hopt.1
  have hensD : IsEnsemble {σ | IsDensityMatrix σ} p ρ :=
    ⟨hens.1, hens.2.1, fun k => hA _ (hens.2.2 k)⟩
  have hmem : avgState p ρ ∈ ensembleAverages A := ⟨n, p, ρ, hens, rfl⟩
  have hsup_le : (⨆ ρ₀ ∈ A, relEntropy ρ₀ (avgState p ρ)) ≤ chiStar A :=
    iSup₂_le (maxdist hA hopt)
  obtain ⟨k, hk⟩ : ∃ k, p k ≠ 0 := by
    by_contra h
    push Not at h
    have := hens.2.1
    simp [h] at this
  have h3 : ∃ ρ₀ ∈ A, relEntropy ρ₀ (avgState p ρ) = chiStar A :=
    ⟨ρ k, hens.2.2 k, eqdist hA hopt k hk⟩
  have hsup_eq : (⨆ ρ₀ ∈ A, relEntropy ρ₀ (avgState p ρ)) = chiStar A :=
    le_antisymm hsup_le (le_iSup₂_of_le (ρ k) (hens.2.2 k) (eqdist hA hopt k hk).ge)
  refine ⟨le_antisymm ?_ ?_, ⟨hmem, hsup_eq⟩, h3, le_antisymm ?_ ?_⟩
  · refine le_iInf₂ fun σ hσ => ?_
    obtain ⟨m, q, τ, hq, rfl⟩ := hσ
    exact chiStar_le hA hopt _
      (avg_density ⟨hq.1, hq.2.1, fun k => hA _ (hq.2.2 k)⟩)
  · exact (iInf₂_le (avgState p ρ) hmem).trans hsup_le
  · exact le_iInf₂ fun σ hσ => chiStar_le hA hopt σ hσ
  · exact (iInf₂_le (avgState p ρ) (avg_density hensD)).trans hsup_le
