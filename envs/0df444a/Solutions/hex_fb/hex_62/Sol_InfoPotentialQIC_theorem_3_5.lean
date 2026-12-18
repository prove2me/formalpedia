-- Prove2me | solution 1 for InfoPotentialQIC.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:33:51.983246+00:00
-- url     : https://prove2.me/submissions/d03ff3ad-c50f-4be0-9059-8dcd0c023265

import Mathlib
import Definitions.hex_ff.hex_d9.Def_InfoPotentialQIC_Potential
import Theorems.hex_c4.hex_44.Thm_InfoPotentialQIC_lemma_3_2
import Theorems.hex_b3.hex_94.Thm_InfoPotentialQIC_lemma_3_3

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC
namespace T35


/-! ### Scalar analysis -/

/-- antiderivative of `u/(1+u)^2 * (l-m)^2/(l+u m)` -/
noncomputable def Gf (l m u : ℝ) : ℝ := l * Real.log ((1 + u) / (l + u * m)) - (m - l) / (1 + u)

/-- partial-fraction form of `u/(1+u)^2 * (l-m)^2/(l+u m)` -/
noncomputable def hf (l m u : ℝ) : ℝ := l / (1 + u) + (m - l) / (1 + u) ^ 2 - l * m / (l + u * m)

lemma hf_eq (l m u : ℝ) (hl : 0 ≤ l) (hm : 0 < m) (hu : 0 < u) :
    hf l m u = u / (1 + u) ^ 2 * ((l - m) ^ 2 / (l + u * m)) := by
  have h1 : 0 < 1 + u := by linarith
  have h2 : 0 < l + u * m := by positivity
  unfold hf
  field_simp
  ring

lemma hasDerivAt_Gf (l m u : ℝ) (hl : 0 ≤ l) (hm : 0 < m) (hu : 0 < u) :
    HasDerivAt (Gf l m) (hf l m u) u := by
  have h1 : 0 < 1 + u := by linarith
  have h2 : 0 < l + u * m := by positivity
  have hq : HasDerivAt (fun u : ℝ => (1 + u) / (l + u * m))
      (((1 : ℝ) * (l + u * m) - (1 + u) * (1 * m)) / (l + u * m) ^ 2) u :=
    ((hasDerivAt_id' u).const_add 1).div (((hasDerivAt_id' u).mul_const m).const_add l) h2.ne'
  have hlog := hq.log (by positivity)
  have hd : HasDerivAt (fun u : ℝ => (m - l) / (1 + u))
      (((0 : ℝ) * (1 + u) - (m - l) * 1) / (1 + u) ^ 2) u :=
    (hasDerivAt_const u (m - l)).div ((hasDerivAt_id' u).const_add 1) h1.ne'
  have := (hlog.const_mul l).sub hd
  unfold Gf
  refine this.congr_deriv ?_
  unfold hf
  field_simp
  ring

lemma continuousOn_Gf (l m : ℝ) (hl : 0 ≤ l) (hm : 0 < m) :
    ContinuousOn (Gf l m) (Set.Ici 0) := by
  rcases hl.eq_or_lt with h | h
  · subst h
    have : Gf 0 m = fun u => -(m / (1 + u)) := by
      funext u; simp [Gf]
    rw [this]
    apply ContinuousOn.neg
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx; simp at hx; linarith
  · unfold Gf
    apply ContinuousOn.sub
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log
      · apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro x hx; simp at hx; positivity
      · intro x hx; simp at hx; positivity
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx; simp at hx; linarith

lemma Gf_zero (l m : ℝ) : Gf l m 0 = -(l * Real.log l) - m + l := by
  simp [Gf, Real.log_inv]
  ring

lemma tendsto_Gf (l m : ℝ) (hl : 0 ≤ l) (hm : 0 < m) :
    Filter.Tendsto (Gf l m) Filter.atTop (nhds (-(l * Real.log m))) := by
  have hden : Filter.Tendsto (fun u : ℝ => m * (l + u * m)) Filter.atTop Filter.atTop := by
    apply Filter.Tendsto.const_mul_atTop hm
    apply Filter.tendsto_atTop_add_const_left
    exact Filter.Tendsto.atTop_mul_const hm Filter.tendsto_id
  have h1 : Filter.Tendsto (fun u : ℝ => (m - l) / (m * (l + u * m))) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds hden
  have hq : Filter.Tendsto (fun u : ℝ => (1 + u) / (l + u * m)) Filter.atTop (nhds (1 / m)) := by
    have h2 : Filter.Tendsto (fun u : ℝ => 1 / m + (m - l) / (m * (l + u * m))) Filter.atTop
        (nhds (1 / m + 0)) := tendsto_const_nhds.add h1
    rw [add_zero] at h2
    apply h2.congr'
    filter_upwards [Filter.eventually_gt_atTop 0] with u hu
    have : 0 < l + u * m := by positivity
    field_simp
    ring
  have hlog := hq.log (by positivity)
  have h3 : Filter.Tendsto (fun u : ℝ => (m - l) / (1 + u)) Filter.atTop (nhds 0) := by
    apply Filter.Tendsto.div_atTop tendsto_const_nhds
    exact Filter.tendsto_atTop_add_const_left _ _ Filter.tendsto_id
  have := (hlog.const_mul l).sub h3
  unfold Gf
  convert this using 2
  simp [Real.log_inv]



lemma suppProj_mulVec_eq_zero {n : Type} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ)
    (hσ : σ.IsHermitian) (v : n → ℂ) (hv : σ *ᵥ v = 0) : suppProj σ *ᵥ v = 0 := by
  unfold suppProj
  rw [hσ.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hs := hσ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  set U : Matrix n n ℂ := (hσ.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hD : diagonal (RCLike.ofReal ∘ hσ.eigenvalues) *ᵥ (star U *ᵥ v) = 0 := by
    have h0 : star U *ᵥ (σ *ᵥ v) = 0 := by rw [hv, mulVec_zero]
    rw [hs, Matrix.mulVec_mulVec] at h0
    have e : star U * (U * diagonal (RCLike.ofReal ∘ hσ.eigenvalues) * star U) =
        diagonal (RCLike.ofReal ∘ hσ.eigenvalues) * star U := by
      rw [← mul_assoc, ← mul_assoc, hUU, Matrix.one_mul]
    rw [e, ← Matrix.mulVec_mulVec] at h0
    exact h0
  have h2 : diagonal (RCLike.ofReal ∘ (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) ∘
      hσ.eigenvalues) *ᵥ (star U *ᵥ v) = 0 := by
    funext i
    have hi := congrFun hD i
    simp only [Matrix.mulVec_diagonal, Function.comp_apply, Pi.zero_apply] at hi ⊢
    rcases mul_eq_zero.mp hi with h | h
    · have : hσ.eigenvalues i = 0 := by simpa using h
      simp [this]
    · simp [h]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2, mulVec_zero]

lemma term_eq (l m u : ℝ) (a : ℂ) (_h : (l : ℂ) + u * m ≠ 0) :
    (star ((l : ℂ) * a - a * m) * (((l : ℂ) - m) * a / ((l : ℂ) + u * m))).re =
      Complex.normSq a * ((l - m) ^ 2 / (l + u * m)) := by
  have e1 : star ((l : ℂ) * a - a * m) = ((l : ℂ) - m) * conj a := by
    simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [e1]
  have e2 : ((l : ℂ) - m) * conj a * (((l : ℂ) - m) * a / ((l : ℂ) + u * m)) =
      ((l : ℂ) - m) ^ 2 / ((l : ℂ) + u * m) * (conj a * a) := by
    field_simp
  rw [e2, ← Complex.normSq_eq_conj_mul_self]
  have e3 : ((l : ℂ) - m) ^ 2 / ((l : ℂ) + u * m) = (((l - m) ^ 2 / (l + u * m) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e3, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem Fu_formula {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (u : ℝ) (hu : 0 < u) (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : SuppLE ρ σ)
    (U : Matrix n ι ℂ) (V : Matrix n κ ℂ) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (lam : ι → ℝ) (mu : κ → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ m, 0 ≤ mu m)
    (hρd : ρ = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ)
    (hσd : σ = V * diagonal (fun m => (mu m : ℂ)) * Vᴴ) :
    Fu u ρ σ = ∑ i, ∑ m, if mu m = 0 then 0 else
       Complex.normSq ((Uᴴ * V) i m) * ((lam i - mu m) ^ 2 / (lam i + u * mu m)) := by
  obtain ⟨-, hPMP, heq, -, -⟩ := (lemma_3_2 u hu ρ σ hρ hσ hsupp).1
  have hFu : Fu u ρ σ = (Matrix.trace ((ρ - σ)ᴴ * fuSolution u ρ σ)).re := rfl
  rw [hFu]
  generalize fuSolution u ρ σ = M at hPMP heq ⊢
  have hUρ : Uᴴ * ρ = diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    rw [hρd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hσV : σ * V = V * diagonal (fun m => (mu m : ℂ)) := by
    rw [hσd, Matrix.mul_assoc, hV, Matrix.mul_one]
  have h1 : Uᴴ * (ρ * M + (u : ℂ) • (M * σ)) * V =
      diagonal (fun i => (lam i : ℂ)) * (Uᴴ * M * V) +
        (u : ℂ) • ((Uᴴ * M * V) * diagonal (fun m => (mu m : ℂ))) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    · rw [← Matrix.mul_assoc, hUρ]; simp only [Matrix.mul_assoc]
    · congr 1
      simp only [Matrix.mul_assoc]; rw [hσV]
  have h2 : Uᴴ * (ρ - σ) * V = diagonal (fun i => (lam i : ℂ)) * (Uᴴ * V) -
      (Uᴴ * V) * diagonal (fun m => (mu m : ℂ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hUρ]
    simp only [Matrix.mul_assoc]
    rw [hσV]
  have hentry : ∀ i m, ((lam i : ℂ) + u * mu m) * (Uᴴ * M * V) i m =
      ((lam i : ℂ) - mu m) * (Uᴴ * V) i m := by
    intro i m
    have := congrFun (congrFun (h1.symm.trans ((congrArg (fun X => Uᴴ * X * V) heq).trans h2)) i) m
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul] at this
    linear_combination this
  have hzero : ∀ i m, mu m = 0 → (Uᴴ * M * V) i m = 0 := by
    intro i m hm
    have hv : σ *ᵥ (fun x => V x m) = 0 := by
      funext x
      have := congrFun (congrFun hσV x) m
      simp only [Matrix.mul_diagonal, hm, Complex.ofReal_zero, mul_zero] at this
      exact this
    have hPv := suppProj_mulVec_eq_zero σ hσ.isHermitian _ hv
    have hMv : M *ᵥ (fun x => V x m) = 0 := by
      rw [hPMP, ← Matrix.mulVec_mulVec, hPv, mulVec_zero]
    have : (Uᴴ * M * V) i m = (Uᴴ *ᵥ (M *ᵥ fun x => V x m)) i := by
      rw [Matrix.mulVec_mulVec]; rfl
    rw [this, hMv, mulVec_zero]; rfl
  have hval : ∀ i m, mu m ≠ 0 → (Uᴴ * M * V) i m =
      ((lam i : ℂ) - mu m) * (Uᴴ * V) i m / ((lam i : ℂ) + u * mu m) := by
    intro i m hm
    have hpos : (0 : ℝ) < lam i + u * mu m := by
      have := lt_of_le_of_ne (hmu m) (Ne.symm hm); have := hlam i; positivity
    have hne : ((lam i : ℂ) + u * mu m) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [eq_div_iff hne, mul_comm]
    exact hentry i m
  -- trace computation
  have hH : (ρ - σ)ᴴ = ρ - σ := by
    rw [conjTranspose_sub, hρ.isHermitian.eq, hσ.isHermitian.eq]
  have htr : Matrix.trace ((ρ - σ)ᴴ * M) =
      Matrix.trace ((Uᴴ * (ρ - σ) * V)ᴴ * (Uᴴ * M * V)) := by
    rw [hH]
    have e : (Uᴴ * (ρ - σ) * V)ᴴ = Vᴴ * (ρ - σ) * U := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH]
      simp only [Matrix.mul_assoc]
    rw [e]
    have e2 : Vᴴ * (ρ - σ) * U * (Uᴴ * M * V) = Vᴴ * ((ρ - σ) * M * V) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hU', Matrix.one_mul]
    rw [e2, Matrix.trace_mul_comm Vᴴ]
    simp only [Matrix.mul_assoc]
    rw [hV', Matrix.mul_one]
  rw [htr, h2]
  generalize hA : Uᴴ * V = A at hzero hval ⊢
  generalize hM' : Uᴴ * M * V = M' at hzero hval ⊢
  have hBdef : diagonal (fun i => (lam i : ℂ)) * A - A * diagonal (fun m => (mu m : ℂ)) =
      Matrix.of (fun i m => (lam i : ℂ) * A i m - A i m * mu m) := by
    ext i m; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hBdef]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  rw [Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  by_cases hm : mu m = 0
  · rw [if_pos hm, hzero i m hm, mul_zero, Complex.zero_re]
  · rw [if_neg hm, hval i m hm]
    have hpos : (0 : ℝ) < lam i + u * mu m := by
      have := lt_of_le_of_ne (hmu m) (Ne.symm hm); have := hlam i; positivity
    have hne : ((lam i : ℂ) + u * mu m) ≠ 0 := by exact_mod_cast hpos.ne'
    exact term_eq (lam i) (mu m) u _ hne



/-! ### Partial traces -/

lemma ptraceR_traceC {T K C : Type} [Fintype T] [Fintype K] [Fintype C]
    (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) : ptraceR (traceC ω) = ptraceR ω := by
  ext t t'
  simp [ptraceR, traceC, Fintype.sum_prod_type]

lemma ptraceL_traceC {T K C : Type} [Fintype T] [Fintype K] [Fintype C]
    (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) : ptraceL (traceC ω) = ptraceR (ptraceL ω) := by
  ext k k'
  simp only [ptraceL, traceC, ptraceR]
  exact Finset.sum_comm

lemma traceC_kron {T K C : Type} [Fintype T] [Fintype K] [Fintype C]
    (α : Matrix T T ℂ) (X : Matrix (K × C) (K × C) ℂ) : traceC (α ⊗ₖ X) = α ⊗ₖ ptraceR X := by
  ext tk tk'
  simp [traceC, ptraceR, Matrix.kronecker_apply, Finset.mul_sum]

lemma ptraceR_eq_sum {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    ptraceR ρ = ∑ b : B, (Matrix.of fun (p : A × B) (a : A) => if p = (a, b) then (1 : ℂ) else 0)ᴴ *
      ρ * (Matrix.of fun (p : A × B) (a : A) => if p = (a, b) then (1 : ℂ) else 0) := by
  ext a a'
  simp [ptraceR, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]

lemma ptraceR_posSemidef {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) : (ptraceR ρ).PosSemidef := by
  rw [ptraceR_eq_sum]
  exact Matrix.posSemidef_sum _ (fun b _ => hρ.conjTranspose_mul_mul_same _)

lemma ptraceL_eq {A B : Type} [Fintype A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    ptraceL ρ = ptraceR (ρ.submatrix (Equiv.prodComm B A) (Equiv.prodComm B A)) := by
  ext b b'
  simp [ptraceL, ptraceR]

lemma traceC_eq {T K C : Type} [Fintype C]
    (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) :
    traceC ω = ptraceR (ω.submatrix (Equiv.prodAssoc T K C) (Equiv.prodAssoc T K C)) := by
  ext tk tk'
  simp [traceC, ptraceR]

lemma ptraceL_posSemidef {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) : (ptraceL ρ).PosSemidef := by
  rw [ptraceL_eq]
  exact ptraceR_posSemidef _ (hρ.submatrix _)

lemma traceC_posSemidef {T K C : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C]
    (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) (hω : ω.PosSemidef) : (traceC ω).PosSemidef := by
  rw [traceC_eq]
  exact ptraceR_posSemidef _ (hω.submatrix _)

lemma trace_ptraceR {A B : Type} [Fintype A] [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) :
    (ptraceR ρ).trace = ρ.trace := by
  simp [ptraceR, Matrix.trace, Fintype.sum_prod_type]

lemma trace_ptraceL {A B : Type} [Fintype A] [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) :
    (ptraceL ρ).trace = ρ.trace := by
  simp only [ptraceL, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma trace_traceC {T K C : Type} [Fintype T] [Fintype K] [Fintype C]
    (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) : (traceC ω).trace = ω.trace := by
  simp [traceC, Matrix.trace, Fintype.sum_prod_type]

lemma ptraceL_conj_kron {T Q T' Q' : Type} [Fintype T] [DecidableEq T] [Fintype Q]
    [Fintype T'] [Fintype Q']
    (A : Matrix T T' ℂ) (B : Matrix Q Q' ℂ) (hA : A * Aᴴ = 1) (ρ : Matrix (T × Q) (T × Q) ℂ) :
    ptraceL ((A ⊗ₖ B)ᴴ * ρ * (A ⊗ₖ B)) = Bᴴ * ptraceL ρ * B := by
  have hAA : ∀ t t', ∑ k, A t' k * star (A t k) = if t' = t then 1 else 0 := by
    intro t t'
    have := congrFun (congrFun hA t') t
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  ext l l'
  simp only [ptraceL, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, star_mul', Finset.sum_mul, Finset.mul_sum]
  have step : ∀ x y x1 i, ∑ a, star (A x1 a) * star (B i l) * ρ (x1, i) (x, y) * (A x a * B y l') =
      (if x = x1 then star (B i l) * ρ (x1, i) (x, y) * B y l' else 0) := by
    intro x y x1 i
    have h := hAA x1 x
    calc ∑ a, star (A x1 a) * star (B i l) * ρ (x1, i) (x, y) * (A x a * B y l')
        = (∑ a, A x a * star (A x1 a)) * (star (B i l) * ρ (x1, i) (x, y) * B y l') := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => ?_); ring
      _ = _ := by rw [h]; split_ifs <;> simp
  calc _ = ∑ x, ∑ y, ∑ x1, ∑ i, ∑ a,
        star (A x1 a) * star (B i l) * ρ (x1, i) (x, y) * (A x a * B y l') := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x1 _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ x, ∑ y, ∑ x1, ∑ i, (if x = x1 then star (B i l) * ρ (x1, i) (x, y) * B y l' else 0) := by
        simp only [step]
    _ = ∑ x, ∑ y, ∑ i, star (B i l) * ρ (x, i) (x, y) * B y l' := by
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_ite_eq]; simp
    _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_comm]

lemma ptraceR_conj_kron {T Q T' Q' : Type} [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype T'] [Fintype Q']
    (A : Matrix T T' ℂ) (B : Matrix Q Q' ℂ) (hB : B * Bᴴ = 1) (ρ : Matrix (T × Q) (T × Q) ℂ) :
    ptraceR ((A ⊗ₖ B)ᴴ * ρ * (A ⊗ₖ B)) = Aᴴ * ptraceR ρ * A := by
  have hBB : ∀ s s', ∑ k, B s' k * star (B s k) = if s' = s then 1 else 0 := by
    intro s s'
    have := congrFun (congrFun hB s') s
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  ext k k'
  simp only [ptraceR, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, star_mul', Finset.sum_mul, Finset.mul_sum]
  have step : ∀ x y x1 i, ∑ b, star (A x1 k) * star (B i b) * ρ (x1, i) (x, y) * (A x k' * B y b) =
      (if y = i then star (A x1 k) * ρ (x1, i) (x, y) * A x k' else 0) := by
    intro x y x1 i
    have h := hBB i y
    calc ∑ b, star (A x1 k) * star (B i b) * ρ (x1, i) (x, y) * (A x k' * B y b)
        = (∑ b, B y b * star (B i b)) * (star (A x1 k) * ρ (x1, i) (x, y) * A x k') := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => ?_); ring
      _ = _ := by rw [h]; split_ifs <;> simp
  calc _ = ∑ x, ∑ y, ∑ x1, ∑ i, ∑ b,
        star (A x1 k) * star (B i b) * ρ (x1, i) (x, y) * (A x k' * B y b) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x1 _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ x, ∑ y, ∑ x1, ∑ i, (if y = i then star (A x1 k) * ρ (x1, i) (x, y) * A x k' else 0) := by
        simp only [step]
    _ = ∑ x, ∑ y, ∑ x1, star (A x1 k) * ρ (x1, y) (x, y) * A x k' := by
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
          Finset.sum_congr rfl (fun x1 _ => ?_)))
        rw [Finset.sum_ite_eq]; simp
    _ = _ := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]



/-! ### Spectral helpers -/

lemma herm_unitary {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 ∧
    (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 := by
  constructor
  · rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  · rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _

lemma herm_decomp {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

lemma herm_cfc {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose]
  rfl

lemma trace_conj {n ι : Type} [Fintype n] [Fintype ι] [DecidableEq ι]
    (U : Matrix n ι ℂ) (hU : Uᴴ * U = 1) (d : ι → ℂ) :
    (U * diagonal d * Uᴴ).trace = ∑ i, d i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]

lemma vnEntropy_eq {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) :
    vnEntropy ρ = ∑ i, -(hρ.eigenvalues i * Real.logb 2 (hρ.eigenvalues i)) := by
  unfold vnEntropy
  rw [herm_cfc ρ hρ, trace_conj _ (herm_unitary ρ hρ).1, Complex.re_sum]
  simp

lemma sum_eigenvalues {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (hρ : ρ.IsHermitian) : ∑ i, hρ.eigenvalues i = (ρ.trace).re := by
  rw [hρ.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp

lemma kron_decomp {T Q : Type} [Fintype T] [DecidableEq T] [Fintype Q] [DecidableEq Q]
    (α : Matrix T T ℂ) (hα : α.IsHermitian) (X : Matrix Q Q ℂ) (hX : X.IsHermitian) :
    ((hα.eigenvectorUnitary : Matrix T T ℂ) ⊗ₖ (hX.eigenvectorUnitary : Matrix Q Q ℂ))ᴴ *
        ((hα.eigenvectorUnitary : Matrix T T ℂ) ⊗ₖ (hX.eigenvectorUnitary : Matrix Q Q ℂ)) = 1 ∧
    ((hα.eigenvectorUnitary : Matrix T T ℂ) ⊗ₖ (hX.eigenvectorUnitary : Matrix Q Q ℂ)) *
        ((hα.eigenvectorUnitary : Matrix T T ℂ) ⊗ₖ (hX.eigenvectorUnitary : Matrix Q Q ℂ))ᴴ = 1 ∧
    α ⊗ₖ X = ((hα.eigenvectorUnitary : Matrix T T ℂ) ⊗ₖ (hX.eigenvectorUnitary : Matrix Q Q ℂ)) *
      diagonal (fun p : T × Q => ((hα.eigenvalues p.1 * hX.eigenvalues p.2 : ℝ) : ℂ)) *
      ((hα.eigenvectorUnitary : Matrix T T ℂ) ⊗ₖ (hX.eigenvectorUnitary : Matrix Q Q ℂ))ᴴ := by
  obtain ⟨h1, h2⟩ := herm_unitary α hα
  obtain ⟨h3, h4⟩ := herm_unitary X hX
  refine ⟨?_, ?_, ?_⟩
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, h1, h3, one_kronecker_one]
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, h2, h4, one_kronecker_one]
  · conv_lhs => rw [herm_decomp α hα, herm_decomp X hX]
    rw [conjTranspose_kronecker, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal]
    congr 3
    funext p
    push_cast
    ring

/-! ### Support inclusion -/

lemma suppLE_of_eq_mul {n : Type} [Fintype n] [DecidableEq n] (ρ σ X : Matrix n n ℂ)
    (h : σ * X = ρ) : SuppLE ρ σ := by
  unfold SuppLE
  rw [← h, Matrix.toLin'_mul]
  exact LinearMap.range_comp_le_range _ _

lemma exists_mul_of {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (V : Matrix n κ ℂ) (hV : Vᴴ * V = 1)
    (hV' : V * Vᴴ = 1) (mu : κ → ℝ) (hσd : σ = V * diagonal (fun m => (mu m : ℂ)) * Vᴴ)
    (hz : ∀ m, mu m = 0 → (Vᴴ * ρ * V) m m = 0) : ∃ X, σ * X = ρ := by
  have hrow : ∀ m, mu m = 0 → ∀ x, (Vᴴ * ρ) m x = 0 := by
    intro m hm x
    have h0 : star (fun y => V y m) ⬝ᵥ (ρ *ᵥ (fun y => V y m)) = 0 := by
      have := hz m hm
      rw [← this]
      simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    have h1 : ρ *ᵥ (fun y => V y m) = 0 := (hρ.dotProduct_mulVec_zero_iff _).mp h0
    have h2 : (Vᴴ * ρ) m x = star ((ρ *ᵥ (fun y => V y m)) x) := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        star_sum, star_mul']
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [hρ.isHermitian.apply y x]
      ring
    rw [h2, h1]; simp
  refine ⟨(V * diagonal (fun m => ((mu m : ℂ))⁻¹) * Vᴴ) * ρ, ?_⟩
  have e1 : σ * (V * diagonal (fun m => ((mu m : ℂ))⁻¹) * Vᴴ) =
      V * diagonal (fun m => if mu m = 0 then (0 : ℂ) else 1) * Vᴴ := by
    rw [hσd]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    congr 3
    funext m
    split_ifs with h
    · simp [h]
    · have : (mu m : ℂ) ≠ 0 := by exact_mod_cast h
      field_simp
  have e2 : diagonal (fun m => if mu m = 0 then (0 : ℂ) else 1) * (Vᴴ * ρ) = Vᴴ * ρ := by
    ext m x
    rw [diagonal_mul]
    split_ifs with h
    · rw [hrow m h x]; simp
    · simp
  calc σ * ((V * diagonal (fun m => ((mu m : ℂ))⁻¹) * Vᴴ) * ρ)
      = (σ * (V * diagonal (fun m => ((mu m : ℂ))⁻¹) * Vᴴ)) * ρ := by
        simp only [Matrix.mul_assoc]
    _ = V * (diagonal (fun m => if mu m = 0 then (0 : ℂ) else 1) * (Vᴴ * ρ)) := by
        rw [e1]; simp only [Matrix.mul_assoc]
    _ = V * (Vᴴ * ρ) := by rw [e2]
    _ = ρ := by rw [← Matrix.mul_assoc, hV', Matrix.one_mul]

lemma suppLE_of {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (V : Matrix n κ ℂ) (hV : Vᴴ * V = 1)
    (hV' : V * Vᴴ = 1) (mu : κ → ℝ) (hσd : σ = V * diagonal (fun m => (mu m : ℂ)) * Vᴴ)
    (hz : ∀ m, mu m = 0 → (Vᴴ * ρ * V) m m = 0) : SuppLE ρ σ := by
  obtain ⟨X, hX⟩ := exists_mul_of ρ σ hρ V hV hV' mu hσd hz
  exact suppLE_of_eq_mul ρ σ X hX

/-! ### Reindexing -/

lemma Fu_reindex {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (e : n' ≃ n) (u : ℝ) (hu : 0 < u) (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hsupp : SuppLE ρ σ) (hsupp' : SuppLE (ρ.submatrix e e) (σ.submatrix e e)) :
    Fu u (ρ.submatrix e e) (σ.submatrix e e) = Fu u ρ σ := by
  have hρH := hρ.isHermitian
  have hσH := hσ.isHermitian
  obtain ⟨hU, hU'⟩ := herm_unitary ρ hρH
  obtain ⟨hV, hV'⟩ := herm_unitary σ hσH
  have hρd := herm_decomp ρ hρH
  have hσd := herm_decomp σ hσH
  generalize (hρH.eigenvectorUnitary : Matrix n n ℂ) = U at hU hU' hρd
  generalize (hσH.eigenvectorUnitary : Matrix n n ℂ) = V at hV hV' hσd
  have hlam : ∀ i, 0 ≤ hρH.eigenvalues i := fun i => hρ.eigenvalues_nonneg i
  have hmu : ∀ i, 0 ≤ hσH.eigenvalues i := fun i => hσ.eigenvalues_nonneg i
  generalize hρH.eigenvalues = lam at hρd hlam
  generalize hσH.eigenvalues = mu at hσd hmu
  have hmulH : ∀ (W W' : Matrix n n ℂ), (W.submatrix e id)ᴴ * W'.submatrix e id = Wᴴ * W' := by
    intro W W'
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id]
    exact Equiv.sum_comp e (fun y => star (W y i) * W' y j)
  have hHmul : ∀ (W : Matrix n n ℂ), W.submatrix e id * (W.submatrix e id)ᴴ =
      (W * Wᴴ).submatrix e e := by
    intro W
    ext x y
    simp [Matrix.mul_apply]
  have hconj : ∀ (W : Matrix n n ℂ) (d : n → ℂ), (W * diagonal d * Wᴴ).submatrix e e =
      W.submatrix e id * diagonal d * (W.submatrix e id)ᴴ := by
    intro W d
    ext x y
    simp [Matrix.mul_apply]
  have hU1 : (U.submatrix e id)ᴴ * U.submatrix e id = 1 := by rw [hmulH, hU]
  have hU2 : U.submatrix e id * (U.submatrix e id)ᴴ = 1 := by
    rw [hHmul, hU', Matrix.submatrix_one_equiv]
  have hV1 : (V.submatrix e id)ᴴ * V.submatrix e id = 1 := by rw [hmulH, hV]
  have hV2 : V.submatrix e id * (V.submatrix e id)ᴴ = 1 := by
    rw [hHmul, hV', Matrix.submatrix_one_equiv]
  have hρd' : ρ.submatrix e e = U.submatrix e id * diagonal (fun i => (lam i : ℂ)) *
      (U.submatrix e id)ᴴ := by rw [hρd, hconj]
  have hσd' : σ.submatrix e e = V.submatrix e id * diagonal (fun i => (mu i : ℂ)) *
      (V.submatrix e id)ᴴ := by rw [hσd, hconj]
  rw [Fu_formula u hu _ _ (hρ.submatrix e) (hσ.submatrix e) hsupp' _ _ hU1 hU2 hV1 hV2 lam mu hlam
    hmu hρd' hσd', Fu_formula u hu ρ σ hρ hσ hsupp U V hU hU' hV hV' lam mu hlam hmu hρd hσd,
    hmulH]



/-- weighted sum over pairs of eigenvalues, dropping zero eigenvalues of the second operator -/
noncomputable def wsum {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → κ → ℝ) (lam : ι → ℝ)
    (mu : κ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i, ∑ m, if mu m = 0 then 0 else c i m * f (lam i) (mu m)

lemma normSq_row_sum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (W : Matrix ι κ ℂ) (hW : W * Wᴴ = 1) (i : ι) : ∑ m, Complex.normSq (W i m) = 1 := by
  have h := congrFun (congrFun hW i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum] at h2
  simpa [Complex.mul_conj, Complex.normSq_apply] using h2

lemma normSq_col_sum {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W : Matrix ι κ ℂ) (hW : Wᴴ * W = 1) (m : κ) : ∑ i, Complex.normSq (W i m) = 1 := by
  have h := congrFun (congrFun hW m) m
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum] at h2
  simpa [Complex.normSq_apply, mul_comm] using h2

lemma complex_sum_nonneg_eq_zero {ι : Type} [Fintype ι] (z : ι → ℂ) (hz : ∀ i, 0 ≤ z i)
    (hs : ∑ i, z i = 0) (i : ι) : z i = 0 := by
  have hre : ∀ j, 0 ≤ (z j).re := fun j => (Complex.nonneg_iff.mp (hz j)).1
  have him : ∀ j, (z j).im = 0 := fun j => ((Complex.nonneg_iff.mp (hz j)).2).symm
  have h1 : ∑ j, (z j).re = 0 := by rw [← Complex.re_sum, hs, Complex.zero_re]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hre j)).mp h1 i (Finset.mem_univ _)
  exact Complex.ext h2 (him i)



/-- `Σ_k ⟨a_k|Y|a_k⟩ log a_k` over the eigenbasis of `α` -/
noncomputable def tlog {T : Type} [Fintype T] [DecidableEq T] (α : Matrix T T ℂ)
    (hα : α.IsHermitian) (Y : Matrix T T ℂ) : ℝ :=
  ∑ k, (((hα.eigenvectorUnitary : Matrix T T ℂ)ᴴ * Y * (hα.eigenvectorUnitary : Matrix T T ℂ))
    k k).re * Real.log (hα.eigenvalues k)

/-- the summand of the relative entropy -/
noncomputable def phiD (l m : ℝ) : ℝ := -(l * Real.log m) - Gf l m 0

lemma log2_mul_vnEntropy {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (hρ : ρ.IsHermitian) :
    Real.log 2 * vnEntropy ρ = -∑ i, hρ.eigenvalues i * Real.log (hρ.eigenvalues i) := by
  rw [vnEntropy_eq ρ hρ, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h2 : Real.log 2 ≠ 0 := by positivity
  rw [Real.logb]
  field_simp

theorem pair_facts {T Q : Type} [Fintype T] [DecidableEq T] [Fintype Q] [DecidableEq Q]
    (α : Matrix T T ℂ) (hα : IsPosDefDensity α) (ρ : Matrix (T × Q) (T × Q) ℂ)
    (hρ : IsDensity ρ) :
    ∃ (c : (T × Q) → (T × Q) → ℝ) (lam mu : (T × Q) → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ m, 0 ≤ mu m) ∧ (∃ Y, (α ⊗ₖ ptraceL ρ) * Y = ρ) ∧
      (∀ u : ℝ, 0 < u → Fu u ρ (α ⊗ₖ ptraceL ρ) =
        wsum c lam mu (fun l m => (l - m) ^ 2 / (l + u * m))) ∧
      wsum c lam mu phiD = Real.log 2 * vnEntropy (ptraceL ρ) - Real.log 2 * vnEntropy ρ -
        tlog α hα.1.isHermitian (ptraceR ρ) := by
  obtain ⟨hρpsd, hρtr⟩ := hρ
  have hαpd := hα.1
  have hαtr := hα.2
  have hρH := hρpsd.isHermitian
  have hαH := hαpd.isHermitian
  have hXpsd : (ptraceL ρ).PosSemidef := ptraceL_posSemidef ρ hρpsd
  have hXH := hXpsd.isHermitian
  obtain ⟨hV, hV', hσd⟩ := kron_decomp α hαH (ptraceL ρ) hXH
  obtain ⟨hU, hU'⟩ := herm_unitary ρ hρH
  obtain ⟨hUa, hUa'⟩ := herm_unitary α hαH
  obtain ⟨hUX, hUX'⟩ := herm_unitary (ptraceL ρ) hXH
  have hρd := herm_decomp ρ hρH
  have hXd := herm_decomp (ptraceL ρ) hXH
  generalize hUdef : (hρH.eigenvectorUnitary : Matrix (T × Q) (T × Q) ℂ) = U at hU hU' hρd
  generalize hUadef : (hαH.eigenvectorUnitary : Matrix T T ℂ) = Ua at hV hV' hσd hUa hUa'
  generalize hUXdef : (hXH.eigenvectorUnitary : Matrix Q Q ℂ) = UX at hV hV' hσd hUX hUX' hXd
  generalize hlamdef : hρH.eigenvalues = lam at hρd
  generalize hadef : hαH.eigenvalues = a at hσd
  generalize hbdef : hXH.eigenvalues = b at hσd hXd
  have hlam : ∀ i, 0 ≤ lam i := fun i => hlamdef ▸ hρpsd.eigenvalues_nonneg i
  have ha : ∀ k, 0 < a k := fun k => hadef ▸ hαpd.eigenvalues_pos k
  have hb : ∀ l, 0 ≤ b l := fun l => hbdef ▸ hXpsd.eigenvalues_nonneg l
  set V := Ua ⊗ₖ UX with hVdef
  set mu : (T × Q) → ℝ := fun p => a p.1 * b p.2 with hmudef
  have hσd' : α ⊗ₖ ptraceL ρ = V * diagonal (fun m => (mu m : ℂ)) * Vᴴ := hσd
  have hmu : ∀ m, 0 ≤ mu m := fun m => mul_nonneg (ha m.1).le (hb m.2)
  have hRpsd : (Vᴴ * ρ * V).PosSemidef := hρpsd.conjTranspose_mul_mul_same V
  have hpL : ptraceL (Vᴴ * ρ * V) = diagonal (fun l => (b l : ℂ)) := by
    rw [hVdef, ptraceL_conj_kron Ua UX hUa' ρ]
    conv_lhs => rw [hXd]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUX, Matrix.one_mul, Matrix.mul_assoc, hUX,
      Matrix.mul_one]
  have hpR : ptraceR (Vᴴ * ρ * V) = Uaᴴ * ptraceR ρ * Ua := by
    rw [hVdef, ptraceR_conj_kron Ua UX hUX' ρ]
  have hz : ∀ m, mu m = 0 → (Vᴴ * ρ * V) m m = 0 := by
    rintro ⟨k, l⟩ hm
    have hbl : b l = 0 := by
      rcases mul_eq_zero.mp hm with h | h
      · exact absurd h (ha k).ne'
      · exact h
    have hsum : ∑ k', (Vᴴ * ρ * V) (k', l) (k', l) = 0 := by
      have := congrFun (congrFun hpL l) l
      simp only [ptraceL, diagonal_apply_eq, hbl, Complex.ofReal_zero] at this
      exact this
    exact complex_sum_nonneg_eq_zero (fun k' => (Vᴴ * ρ * V) (k', l) (k', l))
      (fun k' => hRpsd.diag_nonneg) hsum k
  have hsupp : SuppLE ρ (α ⊗ₖ ptraceL ρ) :=
    suppLE_of ρ (α ⊗ₖ ptraceL ρ) hρpsd V hV hV' mu hσd' hz
  have hY := exists_mul_of ρ (α ⊗ₖ ptraceL ρ) hρpsd V hV hV' mu hσd' hz
  refine ⟨fun i m => Complex.normSq ((Uᴴ * V) i m), lam, mu, hlam, hmu, hY, ?_, ?_⟩
  · intro u hu
    have hσpsd : (α ⊗ₖ ptraceL ρ).PosSemidef := hαpd.posSemidef.kronecker hXpsd
    rw [Fu_formula u hu ρ (α ⊗ₖ ptraceL ρ) hρpsd hσpsd hsupp U V hU hU' hV hV' lam mu hlam hmu
      hρd hσd']
    rfl
  · show wsum (fun i m => Complex.normSq ((Uᴴ * V) i m)) lam mu phiD =
      Real.log 2 * vnEntropy (ptraceL ρ) - Real.log 2 * vnEntropy ρ - tlog α hαH (ptraceR ρ)
    have hW1 : (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V, hV', Matrix.one_mul, hU]
    have hW2 : (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hU', Matrix.one_mul, hV]
    have hR : Vᴴ * ρ * V = (Uᴴ * V)ᴴ * diagonal (fun i => (lam i : ℂ)) * (Uᴴ * V) := by
      rw [hρd, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    generalize hWdef : Uᴴ * V = W at hW1 hW2 hR ⊢
    set c : (T × Q) → (T × Q) → ℝ := fun i m => Complex.normSq (W i m) with hcdef
    have hc0 : ∀ i m, 0 ≤ c i m := fun i m => Complex.normSq_nonneg _
    have F1a : ∀ i, ∑ m, c i m = 1 := fun i => normSq_row_sum W hW1 i
    have F1b : ∀ m, ∑ i, c i m = 1 := fun m => normSq_col_sum W hW2 m
    have F2 : ∀ m, ∑ i, c i m * lam i = ((Vᴴ * ρ * V) m m).re := by
      intro m
      rw [hR, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have e : star (W i m) * (lam i : ℂ) * W i m = ((c i m * lam i : ℝ) : ℂ) := by
        rw [hcdef]
        push_cast
        rw [Complex.normSq_eq_conj_mul_self]
        simp only [Complex.star_def]
        ring
      rw [e, Complex.ofReal_re]
    have F3 : ∀ m, mu m = 0 → ∀ i, c i m * lam i = 0 := by
      intro m hm i
      have h0 : ∑ i, c i m * lam i = 0 := by rw [F2, hz m hm, Complex.zero_re]
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hc0 j m) (hlam j))).mp h0 i
        (Finset.mem_univ _)
    have F4a : ∑ i, lam i = 1 := by rw [← hlamdef, sum_eigenvalues ρ hρH, hρtr, Complex.one_re]
    have hsa : ∑ k, a k = 1 := by rw [← hadef, sum_eigenvalues α hαH, hαtr, Complex.one_re]
    have hsb : ∑ l, b l = 1 := by
      rw [← hbdef, sum_eigenvalues _ hXH, trace_ptraceL, hρtr, Complex.one_re]
    have F4b : ∑ m, mu m = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [hmudef]
      rw [← Finset.sum_mul_sum, hsa, hsb, one_mul]
    have F5a : ∀ k, ∑ l, ((Vᴴ * ρ * V) (k, l) (k, l)).re = ((Uaᴴ * ptraceR ρ * Ua) k k).re := by
      intro k
      rw [← hpR]
      simp [ptraceR, Complex.re_sum]
    have F5b : ∀ l, ∑ k, ((Vᴴ * ρ * V) (k, l) (k, l)).re = b l := by
      intro l
      have := congrFun (congrFun hpL l) l
      simp only [ptraceL, diagonal_apply_eq] at this
      rw [← Complex.re_sum, this, Complex.ofReal_re]
    have stepA : ∀ i m, (if mu m = 0 then 0 else c i m * phiD (lam i) (mu m)) =
        c i m * (lam i * Real.log (lam i)) - c i m * lam i * Real.log (mu m) + c i m * mu m -
          c i m * lam i := by
      intro i m
      split_ifs with hm
      · have h3 := F3 m hm i
        have e : c i m * (lam i * Real.log (lam i)) = (c i m * lam i) * Real.log (lam i) := by ring
        rw [e, h3, hm]
        ring
      · unfold phiD
        rw [Gf_zero]
        ring
    have hw : wsum c lam mu phiD = ∑ i, ∑ m, (c i m * (lam i * Real.log (lam i)) -
        c i m * lam i * Real.log (mu m) + c i m * mu m - c i m * lam i) := by
      unfold wsum
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun m _ => stepA i m))
    have T1 : ∑ i, ∑ m, c i m * (lam i * Real.log (lam i)) = ∑ i, lam i * Real.log (lam i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_mul, F1a, one_mul]
    have T2 : ∑ i, ∑ m, c i m * lam i * Real.log (mu m) =
        ∑ m, ((Vᴴ * ρ * V) m m).re * Real.log (mu m) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [← Finset.sum_mul, F2]
    have T3 : ∑ i, ∑ m, c i m * mu m = 1 := by
      rw [Finset.sum_comm, ← F4b]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [← Finset.sum_mul, F1b, one_mul]
    have T4 : ∑ i, ∑ m, c i m * lam i = 1 := by
      rw [← F4a]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_mul, F1a, one_mul]
    have hsplit : ∑ i, ∑ m, (c i m * (lam i * Real.log (lam i)) -
        c i m * lam i * Real.log (mu m) + c i m * mu m - c i m * lam i) =
        (∑ i, ∑ m, c i m * (lam i * Real.log (lam i))) -
          (∑ i, ∑ m, c i m * lam i * Real.log (mu m)) + (∑ i, ∑ m, c i m * mu m) -
          (∑ i, ∑ m, c i m * lam i) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hC : ∑ m, ((Vᴴ * ρ * V) m m).re * Real.log (mu m) =
        tlog α hαH (ptraceR ρ) + ∑ l, b l * Real.log (b l) := by
      have e : ∀ m : T × Q, ((Vᴴ * ρ * V) m m).re * Real.log (mu m) =
          ((Vᴴ * ρ * V) m m).re * Real.log (a m.1) + ((Vᴴ * ρ * V) m m).re * Real.log (b m.2) := by
        rintro ⟨k, l⟩
        by_cases hbl : b l = 0
        · have : ((Vᴴ * ρ * V) (k, l) (k, l)).re = 0 := by
            rw [hz (k, l) (by simp [hmudef, hbl]), Complex.zero_re]
          rw [this]; ring
        · simp only [hmudef]
          rw [Real.log_mul (ha k).ne' hbl]
          ring
      rw [Finset.sum_congr rfl (fun m _ => e m), Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_prod_type]
        unfold tlog
        rw [hUadef, hadef]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp only
        rw [← Finset.sum_mul, F5a]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        dsimp only
        rw [← Finset.sum_mul, F5b]
    rw [hw, hsplit, T1, T2, T3, T4, hC, log2_mul_vnEntropy (ptraceL ρ) hXH,
      log2_mul_vnEntropy ρ hρH, hbdef, hlamdef]
    ring



lemma continuousOn_hf (l m : ℝ) (hl : 0 ≤ l) (hm : 0 < m) : ContinuousOn (hf l m) (Set.Ioi 0) := by
  unfold hf
  apply ContinuousOn.sub
  · apply ContinuousOn.add
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx; simp at hx; linarith
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx; simp at hx; positivity
  · apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx; simp at hx; positivity

lemma wsum_sub {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → κ → ℝ) (lam : ι → ℝ) (mu : κ → ℝ)
    (f g : ℝ → ℝ → ℝ) :
    wsum c lam mu f - wsum c lam mu g = wsum c lam mu (fun l m => f l m - g l m) := by
  unfold wsum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  split_ifs <;> ring

lemma wsum_mul {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → κ → ℝ) (lam : ι → ℝ) (mu : κ → ℝ)
    (f : ℝ → ℝ → ℝ) (k : ℝ) :
    k * wsum c lam mu f = wsum c lam mu (fun l m => k * f l m) := by
  unfold wsum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  split_ifs <;> ring

lemma wsum_congr {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → κ → ℝ) (lam : ι → ℝ)
    (mu : κ → ℝ) (f g : ℝ → ℝ → ℝ)
    (h : ∀ i m, mu m ≠ 0 → f (lam i) (mu m) = g (lam i) (mu m)) :
    wsum c lam mu f = wsum c lam mu g := by
  unfold wsum
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun m _ => ?_))
  split_ifs with hm
  · rfl
  · rw [h i m hm]

lemma wsum_hasDerivAt {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → κ → ℝ) (lam : ι → ℝ)
    (mu : κ → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ m, 0 ≤ mu m) (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun v => wsum c lam mu (fun l m => Gf l m v))
      (wsum c lam mu (fun l m => hf l m u)) u := by
  unfold wsum
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro m _
  split_ifs with hm
  · exact hasDerivAt_const _ _
  · exact (hasDerivAt_Gf (lam i) (mu m) u (hlam i) (lt_of_le_of_ne (hmu m) (Ne.symm hm)) hu).const_mul _

lemma wsum_continuousOn {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → κ → ℝ) (lam : ι → ℝ)
    (mu : κ → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ m, 0 ≤ mu m) :
    ContinuousOn (fun v => wsum c lam mu (fun l m => Gf l m v)) (Set.Ici 0) := by
  unfold wsum
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro m _
  split_ifs with hm
  · exact continuousOn_const
  · exact continuousOn_const.mul
      (continuousOn_Gf (lam i) (mu m) (hlam i) (lt_of_le_of_ne (hmu m) (Ne.symm hm)))

lemma wsum_tendsto {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → κ → ℝ) (lam : ι → ℝ)
    (mu : κ → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ m, 0 ≤ mu m) :
    Filter.Tendsto (fun v => wsum c lam mu (fun l m => Gf l m v)) Filter.atTop
      (nhds (wsum c lam mu (fun l m => -(l * Real.log m)))) := by
  unfold wsum
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro m _
  split_ifs with hm
  · exact tendsto_const_nhds
  · exact (tendsto_Gf (lam i) (mu m) (hlam i) (lt_of_le_of_ne (hmu m) (Ne.symm hm))).const_mul _

lemma wsum_F_continuousOn {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → κ → ℝ) (lam : ι → ℝ)
    (mu : κ → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ m, 0 ≤ mu m) :
    ContinuousOn (fun v => wsum c lam mu (fun l m => (l - m) ^ 2 / (l + v * m))) (Set.Ioi 0) := by
  unfold wsum
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro m _
  split_ifs with hm
  · exact continuousOn_const
  · have hm' : 0 < mu m := lt_of_le_of_ne (hmu m) (Ne.symm hm)
    apply continuousOn_const.mul
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx; simp at hx; have := hlam i; positivity

lemma wsum_hf_continuousOn {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → κ → ℝ) (lam : ι → ℝ)
    (mu : κ → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ m, 0 ≤ mu m) :
    ContinuousOn (fun v => wsum c lam mu (fun l m => hf l m v)) (Set.Ioi 0) := by
  unfold wsum
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro m _
  split_ifs with hm
  · exact continuousOn_const
  · exact continuousOn_const.mul
      (continuousOn_hf (lam i) (mu m) (hlam i) (lt_of_le_of_ne (hmu m) (Ne.symm hm)))



theorem main {T K C : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (α : Matrix T T ℂ) (hα : IsPosDefDensity α)
    (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) (hω : IsDensity ω) :
    0 ≤ infoPotential α ω - infoPotential α (traceC ω) ∧
      infoPotential α ω - infoPotential α (traceC ω) ≤ 9 / 2 * condMutualInfo ω := by
  have hω' : IsDensity (traceC ω) :=
    ⟨traceC_posSemidef ω hω.1, by rw [trace_traceC]; exact hω.2⟩
  obtain ⟨c, lam, mu, hlam, hmu, ⟨Y, hY⟩, hFu, hD⟩ := pair_facts α hα ω hω
  obtain ⟨c', lam', mu', hlam', hmu', ⟨Y', hY'⟩, hFu', hD'⟩ := pair_facts α hα (traceC ω) hω'
  have hσpsd : (α ⊗ₖ ptraceL ω).PosSemidef :=
    hα.1.posSemidef.kronecker (ptraceL_posSemidef ω hω.1)
  have hsupp : SuppLE ω (α ⊗ₖ ptraceL ω) := suppLE_of_eq_mul _ _ Y hY
  -- reindexing to apply Lemma 3.3
  have hsuppR : SuppLE (ω.submatrix (Equiv.prodAssoc T K C) (Equiv.prodAssoc T K C))
      ((α ⊗ₖ ptraceL ω).submatrix (Equiv.prodAssoc T K C) (Equiv.prodAssoc T K C)) :=
    suppLE_of_eq_mul _ _ (Y.submatrix (Equiv.prodAssoc T K C) (Equiv.prodAssoc T K C))
      (by rw [Matrix.submatrix_mul_equiv, hY])
  have hR1 : ptraceR (ω.submatrix (Equiv.prodAssoc T K C) (Equiv.prodAssoc T K C)) =
      traceC ω := (traceC_eq ω).symm
  have hR2 : ptraceR ((α ⊗ₖ ptraceL ω).submatrix (Equiv.prodAssoc T K C)
      (Equiv.prodAssoc T K C)) = α ⊗ₖ ptraceL (traceC ω) := by
    rw [← traceC_eq, traceC_kron, ← ptraceL_traceC]
  have hgnn : ∀ u : ℝ, 0 < u →
      0 ≤ Fu u ω (α ⊗ₖ ptraceL ω) - Fu u (traceC ω) (α ⊗ₖ ptraceL (traceC ω)) := by
    intro u hu
    have h33 := (lemma_3_3 u hu _ _ (hω.1.submatrix _) (hσpsd.submatrix _) hsuppR).1
    rw [hR1, hR2, Fu_reindex _ u hu ω _ hω.1 hσpsd hsupp hsuppR] at h33
    rw [h33.1]
    exact h33.2
  have hmono : infoPotential α (traceC ω) ≤ infoPotential α ω :=
    (lemma_3_3 1 one_pos _ _ (hω.1.submatrix _) (hσpsd.submatrix _) hsuppR).2 T K C α hα ω hω
  refine ⟨sub_nonneg.mpr hmono, ?_⟩
  -- the explicit functions
  set F : ℝ → ℝ := fun v => wsum c lam mu (fun l m => (l - m) ^ 2 / (l + v * m)) with hFdef
  set F' : ℝ → ℝ := fun v => wsum c' lam' mu' (fun l m => (l - m) ^ 2 / (l + v * m))
    with hF'def
  set G : ℝ → ℝ := fun v => wsum c lam mu (fun l m => Gf l m v) -
    wsum c' lam' mu' (fun l m => Gf l m v) with hGdef
  set H : ℝ → ℝ := fun v => wsum c lam mu (fun l m => hf l m v) -
    wsum c' lam' mu' (fun l m => hf l m v) with hHdef
  set L : ℝ := wsum c lam mu (fun l m => -(l * Real.log m)) -
    wsum c' lam' mu' (fun l m => -(l * Real.log m)) with hLdef
  have hHF : ∀ v, 0 < v → H v = v / (1 + v) ^ 2 * (F v - F' v) := by
    intro v hv
    simp only [hHdef, hFdef, hF'def]
    rw [mul_sub, wsum_mul, wsum_mul]
    congr 1
    · apply wsum_congr
      intro i m hm
      exact hf_eq _ _ _ (hlam i) (lt_of_le_of_ne (hmu m) (Ne.symm hm)) hv
    · apply wsum_congr
      intro i m hm
      exact hf_eq _ _ _ (hlam' i) (lt_of_le_of_ne (hmu' m) (Ne.symm hm)) hv
  have hGderiv : ∀ v, 0 < v → HasDerivAt G (H v) v := fun v hv =>
    (wsum_hasDerivAt c lam mu hlam hmu v hv).sub (wsum_hasDerivAt c' lam' mu' hlam' hmu' v hv)
  have hgF : ∀ v, 0 < v → F v - F' v =
      Fu v ω (α ⊗ₖ ptraceL ω) - Fu v (traceC ω) (α ⊗ₖ ptraceL (traceC ω)) := by
    intro v hv
    rw [hFu v hv, hFu' v hv]
  have hHnn : ∀ v, 0 < v → 0 ≤ H v := by
    intro v hv
    rw [hHF v hv, hgF v hv]
    exact mul_nonneg (by positivity) (hgnn v hv)
  have hGcont : ContinuousOn G (Set.Ici 0) :=
    (wsum_continuousOn c lam mu hlam hmu).sub (wsum_continuousOn c' lam' mu' hlam' hmu')
  have hGmono : MonotoneOn G (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hGcont
    · rw [interior_Ici]
      intro v hv
      exact (hGderiv v hv).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro v hv
      rw [(hGderiv v hv).deriv]
      exact hHnn v hv
  have hGlim : Filter.Tendsto G Filter.atTop (nhds L) :=
    (wsum_tendsto c lam mu hlam hmu).sub (wsum_tendsto c' lam' mu' hlam' hmu')
  have hLG : L - G 0 = Real.log 2 * condMutualInfo ω := by
    have e1 : L - G 0 = wsum c lam mu phiD - wsum c' lam' mu' phiD := by
      have ea : wsum c lam mu (fun l m => -(l * Real.log m)) - wsum c lam mu (fun l m => Gf l m 0)
          = wsum c lam mu phiD := by rw [wsum_sub]; rfl
      have eb : wsum c' lam' mu' (fun l m => -(l * Real.log m)) -
          wsum c' lam' mu' (fun l m => Gf l m 0) = wsum c' lam' mu' phiD := by rw [wsum_sub]; rfl
      rw [← ea, ← eb, hLdef, hGdef]
      ring
    rw [e1, hD, hD', ptraceL_traceC, ptraceR_traceC]
    unfold condMutualInfo
    ring
  have hFcont : ContinuousOn F (Set.uIcc 1 2) := by
    apply (wsum_F_continuousOn c lam mu hlam hmu).mono
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hv
    exact lt_of_lt_of_le one_pos hv.1
  have hF'cont : ContinuousOn F' (Set.uIcc 1 2) := by
    apply (wsum_F_continuousOn c' lam' mu' hlam' hmu').mono
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hv
    exact lt_of_lt_of_le one_pos hv.1
  have hHcont : ContinuousOn H (Set.uIcc 1 2) := by
    apply ((wsum_hf_continuousOn c lam mu hlam hmu).sub
      (wsum_hf_continuousOn c' lam' mu' hlam' hmu')).mono
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hv
    exact lt_of_lt_of_le one_pos hv.1
  have hFint := hFcont.intervalIntegrable (μ := MeasureTheory.volume)
  have hF'int := hF'cont.intervalIntegrable (μ := MeasureTheory.volume)
  have hHint := hHcont.intervalIntegrable (μ := MeasureTheory.volume)
  have hV1 : infoPotential α ω = ∫ v in (1 : ℝ)..2, F v := by
    unfold infoPotential
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hv
    exact hFu v (lt_of_lt_of_le one_pos hv.1)
  have hV2 : infoPotential α (traceC ω) = ∫ v in (1 : ℝ)..2, F' v := by
    unfold infoPotential
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hv
    exact hFu' v (lt_of_lt_of_le one_pos hv.1)
  have hdiff : infoPotential α ω - infoPotential α (traceC ω) = ∫ v in (1 : ℝ)..2, (F v - F' v) := by
    rw [hV1, hV2, intervalIntegral.integral_sub hFint hF'int]
  have hint_le : ∫ v in (1 : ℝ)..2, (F v - F' v) ≤ ∫ v in (1 : ℝ)..2, (9 / 2 : ℝ) * H v := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hFint.sub hF'int) (hHint.const_mul _)
    intro v hv
    have hv0 : 0 < v := lt_of_lt_of_le one_pos hv.1
    rw [hHF v hv0]
    have hg : 0 ≤ F v - F' v := by rw [hgF v hv0]; exact hgnn v hv0
    have hk : 1 ≤ 9 / 2 * (v / (1 + v) ^ 2) := by
      have h1 : 0 < (1 + v) ^ 2 := by positivity
      rw [mul_div_assoc', le_div_iff₀ h1]
      nlinarith [hv.1, hv.2]
    nlinarith
  have hFTC : ∫ v in (1 : ℝ)..2, H v = G 2 - G 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro v hv
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hv
      exact hGderiv v (lt_of_lt_of_le one_pos hv.1)
    · exact hHint
  have hG01 : G 0 ≤ G 1 := hGmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  have hG12 : G 1 ≤ G 2 := hGmono (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr zero_le_two)
    one_le_two
  have hG2L : G 2 ≤ L := by
    apply ge_of_tendsto hGlim
    filter_upwards [Filter.eventually_ge_atTop 2] with v hv
    exact hGmono (Set.mem_Ici.mpr zero_le_two) (Set.mem_Ici.mpr (by linarith)) hv
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hCMI : 0 ≤ condMutualInfo ω := by
    have h1 : 0 ≤ Real.log 2 * condMutualInfo ω := by rw [← hLG]; linarith
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  rw [hdiff]
  calc ∫ v in (1 : ℝ)..2, (F v - F' v) ≤ ∫ v in (1 : ℝ)..2, (9 / 2 : ℝ) * H v := hint_le
    _ = 9 / 2 * (G 2 - G 1) := by rw [intervalIntegral.integral_const_mul, hFTC]
    _ ≤ 9 / 2 * (L - G 0) := by nlinarith
    _ = 9 / 2 * (Real.log 2 * condMutualInfo ω) := by rw [hLG]
    _ ≤ 9 / 2 * condMutualInfo ω := by nlinarith

end T35
end InfoPotentialQIC

open InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Theorem 3.5, p. 12. -/
theorem solution {T K C : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (α : Matrix T T ℂ) (hα : IsPosDefDensity α)
    (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) (hω : IsDensity ω) :
    0 ≤ infoPotential α ω - infoPotential α (traceC ω) ∧
      infoPotential α ω - infoPotential α (traceC ω) ≤ 9 / 2 * condMutualInfo ω :=
  InfoPotentialQIC.T35.main α hα ω hω
