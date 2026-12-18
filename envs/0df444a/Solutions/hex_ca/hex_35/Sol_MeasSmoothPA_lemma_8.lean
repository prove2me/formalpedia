-- Prove2me | solution 1 for MeasSmoothPA.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:45:23.406554+00:00
-- url     : https://prove2.me/submissions/29b1453b-e8ad-4ff3-a13f-75e090ddcf06

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences

open Matrix
open scoped Kronecker ComplexOrder ENNReal

open MeasSmoothPA

namespace L9

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem trace_eq_sum_col {ι : Type*} [Fintype ι] [DecidableEq ι] (U M : Matrix ι ι ℂ) (hU : star U * U = 1)
    (hU' : U * star U = 1) :
    M.trace = ∑ i, star (fun k => U k i) ⬝ᵥ (M *ᵥ fun k => U k i) := by
  have h1 : M.trace = (star U * M * U).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hU', Matrix.mul_one]
  rw [h1, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.star_apply, dotProduct, Pi.star_apply,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

theorem trace_psd_mul_nonneg (Y P : Matrix d d ℂ) (hY : Y.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ (Y * P).trace.re := by
  set hPh := hP.1
  set U := (hPh.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  rw [trace_eq_sum_col U (Y * P) hUU hUU', Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ => ?_)
  have hc : (fun k => U k i) = ⇑(hPh.eigenvectorBasis i) := by funext k; simp [U]
  rw [← Matrix.mulVec_mulVec, hc, hPh.mulVec_eigenvectorBasis, Matrix.mulVec_smul, dotProduct_smul]
  rw [← hc]
  have h1 := hY.dotProduct_mulVec_nonneg (fun k => U k i)
  have h2 := hP.eigenvalues_nonneg i
  rw [Complex.real_smul, Complex.re_ofReal_mul]
  exact mul_nonneg h2 (Complex.nonneg_iff.mp h1).1

theorem coord_le_cPlusNorm {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ cPlusNorm v := by
  unfold cPlusNorm
  have hsplit : ∑ x, |v x| = |v i| + ∑ x ∈ Finset.univ.erase i, |v x| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsplit2 : ∑ x, v x = v i + ∑ x ∈ Finset.univ.erase i, v x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h3 : |∑ x ∈ Finset.univ.erase i, v x| ≤ ∑ x ∈ Finset.univ.erase i, |v x| :=
    Finset.abs_sum_le_sum_abs _ _
  rw [hsplit, hsplit2]
  have h4 : |v i| ≤ |v i + ∑ x ∈ Finset.univ.erase i, v x| + |∑ x ∈ Finset.univ.erase i, v x| := by
    have := abs_sub_le (v i + ∑ x ∈ Finset.univ.erase i, v x) 0 (∑ x ∈ Finset.univ.erase i, v x)
    have e : v i = (v i + ∑ x ∈ Finset.univ.erase i, v x) - ∑ x ∈ Finset.univ.erase i, v x := by ring
    calc |v i| = |(v i + ∑ x ∈ Finset.univ.erase i, v x) - ∑ x ∈ Finset.univ.erase i, v x| := by rw [← e]
      _ ≤ |v i + ∑ x ∈ Finset.univ.erase i, v x| + |∑ x ∈ Finset.univ.erase i, v x| := abs_sub _ _
  linarith

theorem povm_sum (ρ : Matrix d d ℂ) {n : ℕ} (M : Fin n → Matrix d d ℂ) (hM : IsPOVM M) :
    ∑ i, (M i * ρ).trace.re = ρ.trace.re := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hM.2, Matrix.one_mul]

theorem cD_two {ι : Type*} [Fintype ι] (p q : ι → ℝ) : cD 2 p q = ENNReal.log (cQ 2 p q) := by
  unfold cD
  norm_num


section Cl
variable {ι : Type*} [Fintype ι]

theorem posPart_le_cPlusNorm (v : ι → ℝ) : ∑ i, max (v i) 0 ≤ cPlusNorm v := by
  unfold cPlusNorm
  have h : ∀ i, max (v i) 0 = (v i + |v i|) / 2 := by
    intro i
    rcases le_total 0 (v i) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  simp only [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have := le_abs_self (∑ i, v i)
  linarith

theorem cQ_top_of (x q : ι → ℝ) (i : ι) (hx : x i ≠ 0) (hq : q i = 0) : cQ 2 x q = ⊤ := by
  unfold cQ
  rw [ENNReal.sum_eq_top]
  exact ⟨i, Finset.mem_univ _, by rw [if_neg hx, if_pos hq, if_pos (by norm_num)]⟩


theorem cQ2_eq' (x q : ι → ℝ) (hq : ∀ x, 0 ≤ q x) (hxq : ∀ i, q i = 0 → x i = 0) :
    cQ 2 x q = ENNReal.ofReal (∑ i, if q i = 0 then 0 else x i ^ 2 / q i) := by
  have hnn : ∀ i, 0 ≤ (if q i = 0 then 0 else x i ^ 2 / q i) := by
    intro i; split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (hq i)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i)]
  unfold cQ
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hxi : x i = 0
  · rw [if_pos hxi]; split_ifs <;> simp [hxi]
  · have hqi : q i ≠ 0 := fun h => hxi (hxq i h)
    rw [if_neg hxi, if_neg hqi, if_neg hqi, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      Real.rpow_two, div_eq_mul_inv]

theorem cPlusNorm_add (u v : ι → ℝ) : cPlusNorm (u + v) ≤ cPlusNorm u + cPlusNorm v := by
  unfold cPlusNorm
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  have h1 := abs_add_le (∑ x, u x) (∑ x, v x)
  have h2 : ∑ x, |u x + v x| ≤ ∑ x, |u x| + ∑ x, |v x| := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (fun x _ => abs_add_le _ _)
  linarith

theorem cPlusNorm_nonneg_eq (v : ι → ℝ) (hv : ∀ x, 0 ≤ v x) : cPlusNorm v = ∑ x, v x := by
  unfold cPlusNorm
  rw [Finset.sum_congr rfl (fun x _ => abs_of_nonneg (hv x)), abs_of_nonneg (Finset.sum_nonneg (fun x _ => hv x))]
  ring

theorem cDmax_le_of (x q : ι → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (h : ∀ y, x y ≤ lam * q y) :
    cDmax x q ≤ ENNReal.log (ENNReal.ofReal lam) := by
  unfold cDmax
  apply ENNReal.log_le_log
  have := iInf₂_le (f := fun (l : NNReal) (_ : ∀ y, x y ≤ (l : ℝ) * q y) => (l : ℝ≥0∞)) ⟨lam, hlam⟩ h
  refine this.trans (le_of_eq ?_)
  rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hlam]
  rfl

end Cl

theorem psd_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix d d ℂ) (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

theorem psd_rsmul (c : ℝ) (hc : 0 ≤ c) (A : Matrix d d ℂ) (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef :=
  hA.smul (by exact_mod_cast hc)

end L9

/-- **Lemma 8** (Regula–Tomamichel, arXiv:2603.04493v5, Lemma 8, p. 19; restated with proof as (A1),
p. 48). For all quantum states `ρ`, all `σ ≥ 0` and all `ε ∈ [0, 1)`, the hypothesis testing relative
entropy equals the measured smooth Rényi divergence of order 0:
`D_H^ε(ρ‖σ) = D_0^{ε,𝕄}(ρ‖σ) = sup_{ℳ ∈ 𝕄} D_0^{ε,T}(ℳ(ρ)‖ℳ(σ))`, where
`D_0(p‖q) = -log Σ_{x : p(x) > 0} q(x)` (A2) and order-0 smoothing is a supremum (17). -/
theorem solution {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    DH ε ρ σ = D0εM ε ρ σ ∧
      D0εM ε ρ σ = ⨆ (n : ℕ) (M : Fin n → Matrix d d ℂ) (_ : IsPOVM M),
        cD0T ε (measMap M ρ) (measMap M σ)
:= by
  have hD0 : ∀ (M' : Matrix d d ℂ), M'.PosSemidef → (1 - M').PosSemidef → ((1 - M') * ρ).trace.re ≤ ε →
      -ENNReal.log (ENNReal.ofReal (M' * σ).trace.re) ≤ D0εM ε ρ σ := by
    intro M' h1 h2 h3
    set N : Fin 2 → Matrix d d ℂ := ![M', 1 - M'] with hNdef
    have hN : IsPOVM N := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · exact h1
        · exact h2
      · simp [hNdef, Fin.sum_univ_two]
    set p := measMap N ρ with hpdef
    set q := measMap N σ with hqdef
    have hp0 : p 0 = (M' * ρ).trace.re := by simp [hpdef, measMap, hNdef]
    have hp1' : p 1 = ((1 - M') * ρ).trace.re := by simp [hpdef, measMap, hNdef]
    have hq0 : q 0 = (M' * σ).trace.re := by simp [hqdef, measMap, hNdef]
    have hsum : p 0 + p 1 = 1 := by
      rw [hp0, hp1', Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hρ.2, Complex.one_re]
      ring
    have hp1nn : 0 ≤ p 1 := by rw [hp1']; exact L9.trace_psd_mul_nonneg _ ρ h2 hρ.1
    set p' : Fin 2 → ℝ := ![1, 0] with hp'def
    have hmem : p' ∈ smoothSet ε p := by
      refine ⟨fun i => by fin_cases i <;> simp [hp'def], by simp [hp'def, Fin.sum_univ_two], ?_⟩
      unfold cPlusNorm
      simp only [Fin.sum_univ_two, Pi.sub_apply, hp'def, Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 : p 0 - 1 = -p 1 := by linarith
      rw [e1, sub_zero, abs_neg, abs_of_nonneg hp1nn, show -p 1 + p 1 = 0 by ring, abs_zero]
      rw [← hp1'] at h3
      linarith
    have hval : cD0 p' q = -ENNReal.log (ENNReal.ofReal (M' * σ).trace.re) := by
      unfold cD0
      simp [Fin.sum_univ_two, hp'def, hq0]
    have h1' : cD0 p' q ≤ cD0T ε p q := by
      unfold cD0T cSmoothSup
      exact le_iSup₂_of_le p' hmem le_rfl
    have h2' : cD0T ε p q ≤ D0εM ε ρ σ := by
      unfold D0εM measured
      exact le_iSup_of_le 2 (le_iSup_of_le N (le_iSup_of_le hN le_rfl))
    rw [← hval]
    exact h1'.trans h2'
  refine ⟨le_antisymm ?_ ?_, rfl⟩
  · -- DH ≤ D0εM
    unfold DH
    rw [EReal.neg_le]
    calc -D0εM ε ρ σ = ENNReal.log (EReal.exp (-D0εM ε ρ σ)) := (EReal.log_exp _).symm
      _ ≤ _ := by
        apply ENNReal.log_le_log
        refine le_iInf₂ (fun M' hM' => ?_)
        rw [← ENNReal.log_le_log_iff, EReal.log_exp, EReal.neg_le]
        exact hD0 M' hM'.1 hM'.2.1 hM'.2.2
  · -- D0εM ≤ DH
    unfold D0εM measured
    refine iSup_le (fun n => iSup_le (fun M => iSup_le (fun hM => ?_)))
    unfold cD0T cSmoothSup
    refine iSup₂_le (fun p' hp' => ?_)
    set p := measMap M ρ with hpdef
    set q := measMap M σ with hqdef
    set S := Finset.univ.filter (fun i => 0 < p' i) with hS
    set T := ∑ i ∈ S, M i with hT
    have hsplit : T + ∑ i ∈ Finset.univ.filter (fun i => ¬ (0 < p' i)), M i = 1 := by
      rw [hT, Finset.sum_filter_add_sum_filter_not, hM.2]
    have h1T : 1 - T = ∑ i ∈ Finset.univ.filter (fun i => ¬ (0 < p' i)), M i := by
      rw [← hsplit]; abel
    have hfeas : T.PosSemidef ∧ (1 - T).PosSemidef ∧ ((1 - T) * ρ).trace.re ≤ ε := by
      refine ⟨L9.psd_sum S M (fun i _ => hM.1 i), ?_, ?_⟩
      · rw [h1T]; exact L9.psd_sum _ M (fun i _ => hM.1 i)
      · rw [h1T, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        have hle : ∀ i ∈ Finset.univ.filter (fun i => ¬ (0 < p' i)), (M i * ρ).trace.re ≤ max ((p - p') i) 0 := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have hp'0 : p' i = 0 := le_antisymm (not_lt.mp hi.2) (hp'.1 i)
          simp only [Pi.sub_apply, hp'0, sub_zero, hpdef, measMap]
          exact le_max_left _ _
        calc ∑ i ∈ Finset.univ.filter (fun i => ¬ (0 < p' i)), (M i * ρ).trace.re
            ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ (0 < p' i)), max ((p - p') i) 0 := Finset.sum_le_sum hle
          _ ≤ ∑ i, max ((p - p') i) 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => le_max_right _ _)
          _ ≤ cPlusNorm (p - p') := L9.posPart_le_cPlusNorm _
          _ ≤ ε := hp'.2.2
    have hβ : (⨅ (M' : Matrix d d ℂ) (_ : M'.PosSemidef ∧ (1 - M').PosSemidef ∧ ((1 - M') * ρ).trace.re ≤ ε),
        ENNReal.ofReal (M' * σ).trace.re) ≤ ENNReal.ofReal (T * σ).trace.re :=
      iInf₂_le (f := fun (M' : Matrix d d ℂ) (_ : M'.PosSemidef ∧ (1 - M').PosSemidef ∧
        ((1 - M') * ρ).trace.re ≤ ε) => ENNReal.ofReal (M' * σ).trace.re) T hfeas
    have hTσ : (T * σ).trace.re = ∑ i ∈ S, q i := by
      rw [hT, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      rfl
    have hq0 : ∀ i, 0 ≤ q i := fun i => L9.trace_psd_mul_nonneg (M i) σ (hM.1 i) hσ
    have hval : cD0 p' q = -ENNReal.log (ENNReal.ofReal (∑ i ∈ S, q i)) := by
      unfold cD0
      congr 2
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hq0 i), hS, Finset.sum_filter]
    rw [hval]
    unfold DH
    rw [EReal.neg_le_neg_iff]
    apply ENNReal.log_le_log
    rw [← hTσ]
    exact hβ
