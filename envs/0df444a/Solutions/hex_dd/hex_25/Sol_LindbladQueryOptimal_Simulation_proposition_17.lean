-- Prove2me | solution 1 for LindbladQueryOptimal.Simulation.proposition_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:57:27.402487+00:00
-- url     : https://prove2.me/submissions/e8d591ab-2be2-4ee6-a5af-4a0dbe888f09

import Definitions.hex_1a.hex_b9.Def_LindbladQueryOptimal_Simulation_Histories
import Theorems.hex_c5.hex_70.Thm_LindbladQueryOptimal_Simulation_lemma_14
import Theorems.hex_5a.hex_0b.Thm_LindbladQueryOptimal_Simulation_lemma_15
import Theorems.hex_36.hex_52.Thm_LindbladQueryOptimal_Simulation_lemma_16

set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

open LindbladQueryOptimal.Simulation
attribute [local instance] Classical.propDecidable Classical.decEq

namespace P17

lemma sqrt_pow' (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) k), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt hx]

lemma real_bound (τ : ℝ) (hτ : 0 ≤ τ) (q r u v : ℕ)
    (hq : 16 * Real.exp 1 ^ 2 * (1+τ) ≤ q) (hr : 4*q ≤ r)
    (hlo : q ≤ u + v) (hhi : u + v ≤ 4*q) :
    (τ/r)^u * (Real.sqrt (τ/r))^v * (Nat.choose (r+u-1) u : ℝ) *
      Real.sqrt (Nat.choose r v : ℝ) ≤ (Real.exp (3/2) * Real.sqrt (τ/q))^(u+v) := by
  have he1 : (1:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ); linarith
  have he2 : (1:ℝ) ≤ Real.exp 1 ^ 2 := one_le_pow₀ he1
  have hq0 : (0:ℝ) < q := by
    have : (16:ℝ) ≤ 16 * Real.exp 1 ^ 2 * (1+τ) := by nlinarith
    linarith
  have hr0 : (0:ℝ) < r := by
    have : (4*q : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  set s := τ / q with hs
  have hs0 : 0 ≤ s := div_nonneg hτ hq0.le
  have hτq : 16 * τ ≤ q := by nlinarith
  have hs4 : s ≤ 1/16 := by
    rw [hs, div_le_iff₀ hq0]; linarith
  have hsq : Real.sqrt s ≤ 1/4 := by
    rw [show (1/4 : ℝ) = Real.sqrt (1/16) by
      rw [show (1/16 : ℝ) = (1/4)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hs4
  have hsqs : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0
  -- the choose bound for u
  have hu : u ≤ r := by omega
  have hA : (τ/r)^u * (Nat.choose (r+u-1) u : ℝ) ≤ (2*τ)^u / u.factorial := by
    have h1 : (Nat.choose (r+u-1) u : ℝ) ≤ ((r+u-1 : ℕ) : ℝ)^u / u.factorial :=
      Nat.choose_le_pow_div u (r+u-1)
    have h2 : ((r+u-1 : ℕ) : ℝ) ≤ 2 * r := by
      have : r + u - 1 ≤ 2 * r := by omega
      exact_mod_cast this
    have h3 : ((r+u-1 : ℕ) : ℝ)^u ≤ (2*r)^u := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 u
    have hf : (0:ℝ) < u.factorial := by exact_mod_cast Nat.factorial_pos u
    calc (τ/r)^u * (Nat.choose (r+u-1) u : ℝ) ≤ (τ/r)^u * ((2*r)^u / u.factorial) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg hτ hr0.le) u)
          exact h1.trans (div_le_div_of_nonneg_right h3 hf.le)
      _ = (2*τ)^u / u.factorial := by
          rw [← mul_div_assoc, ← mul_pow]
          congr 2
          field_simp
  have hB : (τ/r)^v * (Nat.choose r v : ℝ) ≤ τ^v / v.factorial := by
    have h1 : (Nat.choose r v : ℝ) ≤ (r : ℝ)^v / v.factorial := Nat.choose_le_pow_div v r
    calc (τ/r)^v * (Nat.choose r v : ℝ) ≤ (τ/r)^v * ((r : ℝ)^v / v.factorial) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (div_nonneg hτ hr0.le) v)
      _ = τ^v / v.factorial := by
          rw [← mul_div_assoc, ← mul_pow]
          congr 2
          field_simp
  -- exponential bounds
  have hE1 : (2*τ)^u / u.factorial ≤ (2*s)^u * Real.exp q := by
    have := Real.pow_div_factorial_le_exp _ hq0.le u
    have hf : (0:ℝ) < u.factorial := by exact_mod_cast Nat.factorial_pos u
    calc (2*τ)^u / u.factorial = (2*s)^u * ((q:ℝ)^u / u.factorial) := by
          rw [hs, mul_div_assoc', ← mul_pow]
          congr 2
          field_simp
      _ ≤ (2*s)^u * Real.exp q :=
          mul_le_mul_of_nonneg_left this (pow_nonneg (by positivity) u)
  have hE2 : τ^v / v.factorial ≤ s^v * Real.exp q := by
    have := Real.pow_div_factorial_le_exp _ hq0.le v
    calc τ^v / v.factorial = s^v * ((q:ℝ)^v / v.factorial) := by
          rw [hs, mul_div_assoc', ← mul_pow]
          congr 2
          field_simp
      _ ≤ s^v * Real.exp q := mul_le_mul_of_nonneg_left this (pow_nonneg hs0 v)
  -- 2 s ≤ sqrt s
  have h2s : 2 * s ≤ Real.sqrt s := by
    calc 2 * s = (2 * Real.sqrt s) * Real.sqrt s := by rw [mul_assoc, hsqs]
      _ ≤ 1 * Real.sqrt s := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg s); linarith
      _ = Real.sqrt s := one_mul _
  have hpow2s : (2*s)^u ≤ (Real.sqrt s)^u := pow_le_pow_left₀ (by positivity) h2s u
  -- combine
  have hsqrtB : (Real.sqrt (τ/r))^v * Real.sqrt (Nat.choose r v : ℝ) =
      Real.sqrt ((τ/r)^v * (Nat.choose r v : ℝ)) := by
    rw [Real.sqrt_mul (pow_nonneg (div_nonneg hτ hr0.le) v), sqrt_pow' _ (div_nonneg hτ hr0.le)]
  have hBs : Real.sqrt ((τ/r)^v * (Nat.choose r v : ℝ)) ≤ Real.sqrt s ^ v * Real.exp (q/2) := by
    calc Real.sqrt ((τ/r)^v * (Nat.choose r v : ℝ)) ≤ Real.sqrt (s^v * Real.exp q) :=
          Real.sqrt_le_sqrt (hB.trans hE2)
      _ = Real.sqrt s ^ v * Real.exp (q/2) := by
          rw [Real.sqrt_mul (pow_nonneg hs0 v), sqrt_pow' _ hs0]
          congr 1
          rw [show Real.exp q = Real.exp (q/2) * Real.exp (q/2) by rw [← Real.exp_add, add_halves],
            Real.sqrt_mul_self (Real.exp_pos _).le]
  have hexp : Real.exp q * Real.exp (q/2) ≤ Real.exp (3/2) ^ (u+v) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : (q:ℝ) ≤ (u+v : ℕ) := by exact_mod_cast hlo
    push_cast at this ⊢
    linarith
  calc (τ/r)^u * (Real.sqrt (τ/r))^v * (Nat.choose (r+u-1) u : ℝ) * Real.sqrt (Nat.choose r v : ℝ)
      = ((τ/r)^u * (Nat.choose (r+u-1) u : ℝ)) *
          ((Real.sqrt (τ/r))^v * Real.sqrt (Nat.choose r v : ℝ)) := by ring
    _ ≤ ((2*s)^u * Real.exp q) * (Real.sqrt s ^ v * Real.exp (q/2)) := by
        rw [hsqrtB]
        apply mul_le_mul (hA.trans hE1) hBs (Real.sqrt_nonneg _)
        positivity
    _ ≤ ((Real.sqrt s)^u * Real.exp q) * (Real.sqrt s ^ v * Real.exp (q/2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hpow2s (Real.exp_pos _).le
    _ = (Real.sqrt s)^(u+v) * (Real.exp q * Real.exp (q/2)) := by ring
    _ ≤ (Real.sqrt s)^(u+v) * Real.exp (3/2) ^ (u+v) :=
        mul_le_mul_of_nonneg_left hexp (pow_nonneg (Real.sqrt_nonneg _) _)
    _ = (Real.exp (3/2) * Real.sqrt (τ/q))^(u+v) := by rw [mul_pow, mul_comm]


/-! ### History-preserving contractions -/

section hp
variable {r : ℕ} {e : Type} [Fintype e]

def HPc (D : Op (Valid r 1 e)) : Prop := historyPreserving D ∧ spectral D ≤ 1

omit [Fintype e] in
lemma hp_one {inst : DecidableEq (Valid r 1 e)} : historyPreserving (1 : Op (Valid r 1 e)) := by
  intro x y h
  rw [Matrix.one_apply] at h
  split_ifs at h with hxy
  · subst hxy; exact ⟨rfl, rfl⟩
  · exact absurd rfl h

lemma hp_mul {G D : Op (Valid r 1 e)} (hG : historyPreserving G) (hD : historyPreserving D) :
    historyPreserving (G * D) := by
  intro x y hxy
  rw [Matrix.mul_apply] at hxy
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  have h1 := hG x z (left_ne_zero_of_mul hz)
  have h2 := hD z y (right_ne_zero_of_mul hz)
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

omit [Fintype e] in
lemma hp_smul (c : ℂ) {D : Op (Valid r 1 e)} (hD : historyPreserving D) :
    historyPreserving (c • D) := by
  intro x y h
  rw [Matrix.smul_apply, smul_eq_mul] at h
  exact hD x y (right_ne_zero_of_mul h)

omit [Fintype e] in
lemma hp_sub {G D : Op (Valid r 1 e)} (hG : historyPreserving G) (hD : historyPreserving D) :
    historyPreserving (G - D) := by
  intro x y h
  rw [Matrix.sub_apply] at h
  by_cases hg : G x y = 0
  · rw [hg, zero_sub, neg_ne_zero] at h; exact hD x y h
  · exact hG x y hg

lemma norm_le_one_of_proj {ι : Type} [Fintype ι] (P : Matrix ι ι ℂ)
    (hP : Pᴴ * P = P) : ‖P‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hP] at h
  by_contra hc
  push Not at hc
  have : ‖P‖ * 1 < ‖P‖ * ‖P‖ := mul_lt_mul_of_pos_left hc (by linarith)
  linarith

lemma norm_le_one_of_isom {ι : Type} [Fintype ι] {inst : DecidableEq ι} (U : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := norm_le_one_of_proj 1 (by simp)
  nlinarith [norm_nonneg U]

lemma HPc_mul {G D : Op (Valid r 1 e)} (hG : HPc G) (hD : HPc D) : HPc (G * D) := by
  refine ⟨hp_mul hG.1 hD.1, ?_⟩
  unfold spectral
  calc ‖G * D‖ ≤ ‖G‖ * ‖D‖ := Matrix.l2_opNorm_mul G D
    _ ≤ 1 * 1 := mul_le_mul hG.2 hD.2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma HPc_one {inst : DecidableEq (Valid r 1 e)} : HPc (1 : Op (Valid r 1 e)) :=
  ⟨hp_one, norm_le_one_of_proj 1 (by simp)⟩

lemma HPc_negI {inst : DecidableEq (Valid r 1 e)} :
    HPc ((-Complex.I) • (1 : Op (Valid r 1 e))) := by
  refine ⟨hp_smul _ hp_one, ?_⟩
  unfold spectral
  refine (norm_smul_le _ _).trans ?_
  rw [norm_neg, Complex.norm_I, one_mul]
  exact norm_le_one_of_proj 1 (by simp)

end hp

/-! ### Words -/

section words
variable {r : ℕ} {a e : Type} [Fintype a] [Fintype e]
variable (Bin Bout : Matrix e a ℂ) (δ : ℝ)

lemma word_nil (D : ℕ → Op (Valid r 1 (Sum e e))) : singleWord Bin Bout δ [] D = D 0 := by
  simp [singleWord]

lemma word_snoc (σ : List Bool) (b : Bool) (D : ℕ → Op (Valid r 1 (Sum e e))) :
    singleWord Bin Bout δ (σ ++ [b]) D =
      D (σ.length + 1) * (if b then singleDeltaJ Bin Bout δ else singleDeltaR Bin δ) *
        singleWord Bin Bout δ σ D := by
  unfold singleWord
  rw [List.zipIdx_append, List.foldl_append, List.zipIdx_singleton]
  simp

lemma word_congr (σ : List Bool) (D D' : ℕ → Op (Valid r 1 (Sum e e)))
    (h : ∀ i ≤ σ.length, D i = D' i) :
    singleWord Bin Bout δ σ D = singleWord Bin Bout δ σ D' := by
  induction σ using List.reverseRecOn with
  | nil => rw [word_nil, word_nil, h 0 (by simp)]
  | append_singleton σ b ih =>
    rw [word_snoc, word_snoc, ih (fun i hi => h i (by simp; omega)), h (σ.length + 1) (by simp)]

lemma word_mul_left (G : Op (Valid r 1 (Sum e e))) (σ : List Bool)
    (D : ℕ → Op (Valid r 1 (Sum e e))) :
    G * singleWord Bin Bout δ σ D =
      singleWord Bin Bout δ σ (Function.update D σ.length (G * D σ.length)) := by
  induction σ using List.reverseRecOn with
  | nil => simp [word_nil]
  | append_singleton σ b ih =>
    simp only [List.length_append, List.length_singleton]
    rw [word_snoc, word_snoc]
    have hc : singleWord Bin Bout δ σ
        (Function.update D (σ.length + 1) (G * D (σ.length + 1))) = singleWord Bin Bout δ σ D := by
      apply word_congr
      intro i hi
      rw [Function.update_of_ne (by omega)]
    rw [hc, Function.update_self, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

lemma word_letter (U : Op (Valid r 1 (Sum e e))) (b : Bool) (σ : List Bool)
    (D : ℕ → Op (Valid r 1 (Sum e e))) :
    ((-Complex.I) • (if b then singleDeltaJ Bin Bout δ else singleDeltaR Bin δ)) * U *
        singleWord Bin Bout δ σ D =
      singleWord Bin Bout δ (σ ++ [b])
        (Function.update (Function.update D σ.length (U * D σ.length)) (σ.length + 1)
          ((-Complex.I) • 1)) := by
  rw [word_snoc]
  have hc : singleWord Bin Bout δ σ (Function.update (Function.update D σ.length
      (U * D σ.length)) (σ.length + 1) ((-Complex.I) • 1)) = U * singleWord Bin Bout δ σ D := by
    rw [word_mul_left]
    apply word_congr
    intro i hi
    rw [Function.update_of_ne (by omega)]
  rw [hc, Function.update_self]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]

end words

/-! ### Weighted sums of words -/

inductive WS (n a r : ℕ) (δ y : ℝ) : Op (Valid r 1 (Sum (Bits a) (Bits a))) → ℕ → ℕ → ℝ → Prop
  | zero (lo hi : ℕ) : WS n a r δ y 0 lo hi 0
  | word (σ : List Bool) (D : ℕ → Op (Valid r 1 (Sum (Bits a) (Bits a))))
      (hD : ∀ i ≤ σ.length, HPc (D i)) (c : ℂ) :
      WS n a r δ y (c • singleWord (padding n a) (padding n a) δ σ D) σ.length σ.length
        (‖c‖ * y ^ σ.length)
  | add {M N : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi : ℕ} {β γ : ℝ} :
      WS n a r δ y M lo hi β → WS n a r δ y N lo hi γ → WS n a r δ y (M + N) lo hi (β + γ)
  | mono {M : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi lo' hi' : ℕ} {β β' : ℝ} :
      WS n a r δ y M lo hi β → lo' ≤ lo → hi ≤ hi' → β ≤ β' → WS n a r δ y M lo' hi' β'

section ws
variable {n a r : ℕ} {δ y : ℝ}

lemma WS.nonneg (hy : 0 ≤ y) {M : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi : ℕ} {β : ℝ}
    (h : WS n a r δ y M lo hi β) : 0 ≤ β := by
  induction h with
  | zero => exact le_refl 0
  | word σ D hD c => positivity
  | add _ _ ih1 ih2 => exact add_nonneg ih1 ih2
  | mono _ _ _ hβ ih => exact ih.trans hβ

lemma WS.smul (c : ℂ) {M : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi : ℕ} {β : ℝ}
    (h : WS n a r δ y M lo hi β) : WS n a r δ y (c • M) lo hi (‖c‖ * β) := by
  induction h with
  | zero lo hi => rw [smul_zero, mul_zero]; exact WS.zero lo hi
  | word σ D hD c' =>
      rw [smul_smul]
      have := WS.word (n := n) (a := a) (r := r) (δ := δ) (y := y) σ D hD (c * c')
      rwa [norm_mul, mul_assoc] at this
  | add _ _ ih1 ih2 => rw [smul_add, mul_add]; exact ih1.add ih2
  | mono _ h1 h2 hβ ih => exact ih.mono h1 h2 (mul_le_mul_of_nonneg_left hβ (norm_nonneg c))

lemma WS.mulG {G : Op (Valid r 1 (Sum (Bits a) (Bits a)))} (hG : HPc G)
    {M : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi : ℕ} {β : ℝ}
    (h : WS n a r δ y M lo hi β) : WS n a r δ y (G * M) lo hi β := by
  induction h with
  | zero lo hi => rw [Matrix.mul_zero]; exact WS.zero lo hi
  | word σ D hD c =>
      rw [Matrix.mul_smul, word_mul_left]
      refine WS.word σ _ (fun i hi => ?_) c
      rcases eq_or_ne i σ.length with rfl | hne
      · rw [Function.update_self]; exact HPc_mul hG (hD _ le_rfl)
      · rw [Function.update_of_ne hne]; exact hD i hi
  | add _ _ ih1 ih2 => rw [Matrix.mul_add]; exact ih1.add ih2
  | mono _ h1 h2 hβ ih => exact ih.mono h1 h2 hβ

lemma WS.mulE (hy : 0 ≤ y) {U : Op (Valid r 1 (Sum (Bits a) (Bits a)))} (hU : HPc U) (b : Bool)
    {M : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi : ℕ} {β : ℝ}
    (h : WS n a r δ y M lo hi β) :
    WS n a r δ y (((-Complex.I) • (if b then singleDeltaJ (padding n a) (padding n a) δ
        else singleDeltaR (padding n a) δ)) * U * M) (lo+1) (hi+1) (y * β) := by
  induction h with
  | zero lo hi => rw [Matrix.mul_zero, mul_zero]; exact WS.zero _ _
  | word σ D hD c =>
      rw [Matrix.mul_smul, word_letter]
      refine WS.mono (WS.word (σ ++ [b]) _ ?_ c) (by simp) (by simp) (le_of_eq ?_)
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        rcases eq_or_ne i (σ.length + 1) with rfl | h1
        · rw [Function.update_self]; exact HPc_negI
        · rw [Function.update_of_ne h1]
          rcases eq_or_ne i σ.length with rfl | h2
          · rw [Function.update_self]; exact HPc_mul hU (hD _ le_rfl)
          · rw [Function.update_of_ne h2]; exact hD i (by omega)
      · simp only [List.length_append, List.length_singleton]
        ring
  | add _ _ ih1 ih2 => rw [Matrix.mul_add, mul_add]; exact ih1.add ih2
  | mono _ h1 h2 hβ ih => exact ih.mono (by omega) (by omega) (mul_le_mul_of_nonneg_left hβ hy)

lemma WS.bound {q : ℕ}
    (hbound : ∀ (σ : List Bool) (D : ℕ → Op (Valid r 1 (Sum (Bits a) (Bits a)))),
      (∀ i ≤ σ.length, HPc (D i)) → q ≤ σ.length → σ.length ≤ 4*q →
      spectral (singleWord (padding n a) (padding n a) δ σ D) ≤ y^σ.length)
    {M : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi : ℕ} {β : ℝ}
    (h : WS n a r δ y M lo hi β) : q ≤ lo → hi ≤ 4*q → spectral M ≤ β := by
  induction h with
  | zero => intros; simp [spectral]
  | word σ D hD c =>
      intro h1 h2
      unfold spectral
      exact (norm_smul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hbound σ D hD h1 h2) (norm_nonneg _))
  | add _ _ ih1 ih2 =>
      intro h1 h2
      unfold spectral at *
      exact (norm_add_le _ _).trans (add_le_add (ih1 h1 h2) (ih2 h1 h2))
  | mono _ hlo hhi hβ ih => intro h1 h2; exact (ih (h1.trans hlo) (hhi.trans h2)).trans hβ

end ws


/-! ### Composite multiplications -/

section comp
variable {n a r : ℕ} {δ y : ℝ}

lemma WS.mulER (hy : 0 ≤ y) {U : Op (Valid r 1 (Sum (Bits a) (Bits a)))} (hU : HPc U)
    {M : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi : ℕ} {β : ℝ}
    (h : WS n a r δ y M lo hi β) :
    WS n a r δ y (((-Complex.I) • singleDeltaR (padding n a) δ) * U * M) (lo+1) (hi+1) (y * β) := by
  have := WS.mulE hy hU false h
  rwa [if_neg Bool.false_ne_true] at this

lemma WS.mulEJ (hy : 0 ≤ y) {U : Op (Valid r 1 (Sum (Bits a) (Bits a)))} (hU : HPc U)
    {M : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi : ℕ} {β : ℝ}
    (h : WS n a r δ y M lo hi β) :
    WS n a r δ y (((-Complex.I) • singleDeltaJ (padding n a) (padding n a) δ) * U * M)
      (lo+1) (hi+1) (y * β) := by
  have := WS.mulE hy hU true h
  rwa [if_pos rfl] at this

lemma WS.mulEsum (hy : 0 ≤ y) {U : Op (Valid r 1 (Sum (Bits a) (Bits a)))} (hU : HPc U)
    {M : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi : ℕ} {β : ℝ}
    (h : WS n a r δ y M lo hi β) :
    WS n a r δ y ((((-Complex.I) • singleDeltaR (padding n a) δ) * U +
      ((-Complex.I) • singleDeltaJ (padding n a) (padding n a) δ) * U) * M)
      (lo+1) (hi+1) (2 * y * β) := by
  rw [Matrix.add_mul]
  exact ((WS.mulER hy hU h).add (WS.mulEJ hy hU h)).mono le_rfl le_rfl (le_of_eq (by ring))

lemma WS.mulBE (hy : 0 ≤ y) {B U : Op (Valid r 1 (Sum (Bits a) (Bits a)))} (hB : HPc B)
    (hU : HPc U) {M : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi : ℕ} {β : ℝ}
    (h : WS n a r δ y M lo hi β) :
    WS n a r δ y ((B + (((-Complex.I) • singleDeltaR (padding n a) δ) * U +
      ((-Complex.I) • singleDeltaJ (padding n a) (padding n a) δ) * U)) * M)
      lo (hi+1) ((1 + 2 * y) * β) := by
  rw [Matrix.add_mul]
  exact (((WS.mulG hB h).mono le_rfl (Nat.le_succ _) le_rfl).add
    ((WS.mulEsum hy hU h).mono (Nat.le_succ _) le_rfl le_rfl)).mono le_rfl le_rfl
    (le_of_eq (by ring))

lemma WS.mulBpow {B : Op (Valid r 1 (Sum (Bits a) (Bits a)))} (hB : HPc B) (k : ℕ)
    {M : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi : ℕ} {β : ℝ}
    (h : WS n a r δ y M lo hi β) : WS n a r δ y (B^k * M) lo hi β := by
  induction k with
  | zero => rw [pow_zero, Matrix.one_mul]; exact h
  | succ k ih => rw [pow_succ', Matrix.mul_assoc]; exact WS.mulG hB ih

lemma WS.T (hy : 0 ≤ y) {B U : Op (Valid r 1 (Sum (Bits a) (Bits a)))} (hB : HPc B)
    (hU : HPc U) (k : ℕ) {M : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi : ℕ} {β : ℝ}
    (h : WS n a r δ y M lo hi β) :
    WS n a r δ y (((B + (((-Complex.I) • singleDeltaR (padding n a) δ) * U +
      ((-Complex.I) • singleDeltaJ (padding n a) (padding n a) δ) * U))^k - B^k) * M)
      (lo+1) (hi+k) (((1 + 2 * y)^k - 1) * β) := by
  induction k with
  | zero =>
      simp only [pow_zero, sub_self, Matrix.zero_mul]
      exact (WS.zero _ _).mono le_rfl le_rfl (le_of_eq (by ring))
  | succ k ih =>
      set E := ((-Complex.I) • singleDeltaR (padding n a) δ) * U +
        ((-Complex.I) • singleDeltaJ (padding n a) (padding n a) δ) * U with hE
      have e : ((B + E)^(k+1) - B^(k+1)) * M = (B + E) * (((B + E)^k - B^k) * M) + E * (B^k * M) := by
        rw [pow_succ', pow_succ']
        simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      rw [e]
      have h1 := WS.mulBE hy hB hU ih
      have h2 := WS.mulEsum hy hU (WS.mulBpow hB k h)
      exact (h1.add (h2.mono le_rfl (by omega) le_rfl)).mono le_rfl (by omega)
        (le_of_eq (by ring))

lemma WS.R (hy : 0 ≤ y) {B U : Op (Valid r 1 (Sum (Bits a) (Bits a)))} (hB : HPc B)
    (hU : HPc U) (hann : (1/2 : ℂ) • (B^2 + B^4) = 0)
    {M : Op (Valid r 1 (Sum (Bits a) (Bits a)))} {lo hi : ℕ} {β : ℝ}
    (h : WS n a r δ y M lo hi β) :
    WS n a r δ y (((1/2 : ℂ) • ((B + (((-Complex.I) • singleDeltaR (padding n a) δ) * U +
      ((-Complex.I) • singleDeltaJ (padding n a) (padding n a) δ) * U))^2 +
      (B + (((-Complex.I) • singleDeltaR (padding n a) δ) * U +
      ((-Complex.I) • singleDeltaJ (padding n a) (padding n a) δ) * U))^4)) * M)
      (lo+1) (hi+4) ((1/2 * (((1 + 2*y)^2 - 1) + ((1 + 2*y)^4 - 1))) * β) := by
  set E := ((-Complex.I) • singleDeltaR (padding n a) δ) * U +
    ((-Complex.I) • singleDeltaJ (padding n a) (padding n a) δ) * U with hE
  have e : (1/2 : ℂ) • ((B + E)^2 + (B + E)^4) =
      (1/2 : ℂ) • (((B + E)^2 - B^2) + ((B + E)^4 - B^4)) := by
    have : (1/2 : ℂ) • ((B + E)^2 + (B + E)^4) =
        (1/2 : ℂ) • (((B + E)^2 - B^2) + ((B + E)^4 - B^4)) + (1/2 : ℂ) • (B^2 + B^4) := by
      rw [← smul_add]; congr 1; abel
    rw [this, hann, add_zero]
  rw [e, Matrix.smul_mul, Matrix.add_mul]
  have h2 := WS.T hy hB hU 2 h
  have h4 := WS.T hy hB hU 4 h
  have h24 := ((h2.mono le_rfl (by omega) le_rfl).add h4).smul (1/2 : ℂ)
  refine h24.mono le_rfl le_rfl (le_of_eq ?_)
  rw [show ‖(1/2 : ℂ)‖ = 1/2 by norm_num]
  ring

lemma WS.Rpow (hy : 0 ≤ y) {B U : Op (Valid r 1 (Sum (Bits a) (Bits a)))} (hB : HPc B)
    (hU : HPc U) (hann : (1/2 : ℂ) • (B^2 + B^4) = 0) (k : ℕ) :
    WS n a r δ y (((1/2 : ℂ) • ((B + (((-Complex.I) • singleDeltaR (padding n a) δ) * U +
      ((-Complex.I) • singleDeltaJ (padding n a) (padding n a) δ) * U))^2 +
      (B + (((-Complex.I) • singleDeltaR (padding n a) δ) * U +
      ((-Complex.I) • singleDeltaJ (padding n a) (padding n a) δ) * U))^4))^k)
      k (4*k) ((1/2 * (((1 + 2*y)^2 - 1) + ((1 + 2*y)^4 - 1)))^k) := by
  induction k with
  | zero =>
      rw [pow_zero, pow_zero]
      have hw := WS.word (n := n) (a := a) (r := r) (δ := δ) (y := y) []
        (fun _ => (1 : Op (Valid r 1 (Sum (Bits a) (Bits a))))) (fun _ _ => HPc_one) (1 : ℂ)
      rw [one_smul, word_nil] at hw
      exact hw.mono (by simp) (by simp) (by simp)
  | succ k ih =>
      rw [pow_succ' _ k, pow_succ' _ k]
      exact (WS.R hy hB hU hann ih).mono le_rfl (by omega) le_rfl

end comp


/-! ### Block-diagonal operators on the valid space -/

section bd

def bd {r m : ℕ} {E : Type} (f : Op E) : Op (Valid r m E) :=
  fun x y => if x.val.1 = y.val.1 ∧ x.val.2.1 = y.val.2.1 then f x.val.2.2 y.val.2.2 else 0

lemma bd_mul {r m : ℕ} {E : Type} [Fintype E] (f g : Op E) :
    bd (r := r) (m := m) f * bd g = bd (f * g) := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hxy : x.val.1 = y.val.1 ∧ x.val.2.1 = y.val.2.1
  · have hv : ∀ w : E, valid ((x.val.1, x.val.2.1, w) : Private r m E) := fun w k hk => x.2 k hk
    let emb : E → Valid r m E := fun w => ⟨(x.val.1, x.val.2.1, w), hv w⟩
    have hinj : Function.Injective emb := by
      intro w w' h
      have := congrArg (fun z : Valid r m E => z.val.2.2) h
      simpa [emb] using this
    symm
    simp only [bd, Matrix.mul_apply]
    rw [if_pos hxy]
    apply Fintype.sum_of_injective emb hinj
    · intro z hz
      by_cases hz' : x.val.1 = z.val.1 ∧ x.val.2.1 = z.val.2.1
      · exfalso; apply hz
        refine ⟨z.val.2.2, ?_⟩
        apply Subtype.ext
        simp only [emb]
        obtain ⟨⟨z1, z2, z3⟩, _⟩ := z
        simp only at hz'
        rw [hz'.1, hz'.2]
      · rw [if_neg hz', zero_mul]
    · intro w
      simp only [emb]
      rw [if_pos hxy]; simp
  · simp only [bd, hxy, if_false]
    apply Finset.sum_eq_zero
    intro z _
    by_cases h1 : x.val.1 = z.val.1 ∧ x.val.2.1 = z.val.2.1
    · have h2 : ¬ (z.val.1 = y.val.1 ∧ z.val.2.1 = y.val.2.1) := by
        rintro ⟨a1, a2⟩; exact hxy ⟨h1.1.trans a1, h1.2.trans a2⟩
      simp [h2]
    · simp [h1]

lemma bd_one {r m : ℕ} {E : Type} [Fintype E] {i1 : DecidableEq E}
    {i2 : DecidableEq (Valid r m E)} : bd (r := r) (m := m) (1 : Op E) = 1 := by
  ext x y
  simp only [bd, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    by_cases hxy : x.val.1 = y.val.1 ∧ x.val.2.1 = y.val.2.1
    · rw [if_pos hxy, if_neg]
      intro he; apply h
      obtain ⟨⟨x1, x2, x3⟩, _⟩ := x
      obtain ⟨⟨y1, y2, y3⟩, _⟩ := y
      simp only at hxy he
      apply Subtype.ext
      simp [hxy.1, hxy.2, he]
    · rw [if_neg hxy]

lemma bd_conjTranspose {r m : ℕ} {E : Type} (f : Op E) :
    (bd (r := r) (m := m) f)ᴴ = bd fᴴ := by
  ext x y
  simp only [bd, Matrix.conjTranspose_apply]
  by_cases h : x.val.1 = y.val.1 ∧ x.val.2.1 = y.val.2.1
  · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h, star_zero]

lemma hp_bd {r : ℕ} {E : Type} (f : Op E) : historyPreserving (bd (r := r) (m := 1) f) := by
  intro x y h
  unfold bd at h
  split_ifs at h with hxy
  · exact hxy
  · exact absurd rfl h

end bd


/-! ### The operator facts -/

section facts


lemma hpc_U {r a : ℕ} (O : Op (Bits a)) (hO1 : Oᴴ * O = 1) (hO2 : O * Oᴴ = 1) :
    HPc (restrictedOracle (r := r) (m := 1) (oracleLift O)) := by
  have hOl : oracleLift O = Matrix.fromBlocks 0 Oᴴ O 0 := rfl
  have hOO : oracleLift O * oracleLift O = 1 := by
    rw [hOl, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    rw [hO1, hO2, Matrix.fromBlocks_one]
  have hOh : (oracleLift O)ᴴ = oracleLift O := by
    rw [hOl, Matrix.fromBlocks_conjTranspose]; simp
  have hUbd : restrictedOracle (r := r) (m := 1) (oracleLift O) = bd (oracleLift O) := rfl
  have hUU : (restrictedOracle (r := r) (m := 1) (oracleLift O))ᴴ *
      restrictedOracle (r := r) (m := 1) (oracleLift O) = 1 := by
    rw [hUbd, bd_conjTranspose, hOh, bd_mul, hOO, bd_one]
  exact ⟨hUbd ▸ hp_bd _, norm_le_one_of_isom _ hUU⟩

lemma inj1_eq {a b : Type} [DecidableEq b] :
    (inj1 : Matrix (Sum a b) b ℂ) = Matrix.fromRows 0 1 := by
  ext (x|x) y <;> simp [inj1, Matrix.one_apply]

lemma singleP_facts {a e : Type} [Fintype a] [Fintype e] (Bout : Matrix e a ℂ)
    (hB : Boutᴴ * Bout = 1) :
    (singleP Bout)ᴴ = singleP Bout ∧ singleP Bout * singleP Bout = singleP Bout := by
  have hV1 : V1 Bout = Matrix.fromRows (0 : Matrix e a ℂ) Bout := by
    show (inj1 : Matrix (Sum e e) e ℂ) * Bout = _
    rw [inj1_eq, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have p11 : (V1 Bout)ᴴ * V1 Bout = 1 := by
    rw [hV1, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows]; simp [hB]
  constructor
  · unfold singleP
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · unfold singleP
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V1 Bout)ᴴ, p11, Matrix.one_mul]

lemma hpc_IQ {r n a : ℕ} (hBout : (padding n a)ᴴ * padding n a = 1) :
    HPc (Complex.I • (1 - jumpProjection (r := r) (m := 1) (singleP (padding n a)))) := by
  obtain ⟨hPh, hPP⟩ := singleP_facts (padding n a) (by convert hBout)
  have hQbd : jumpProjection (r := r) (m := 1) (singleP (padding n a)) =
      bd (singleP (padding n a)) := rfl
  have hQh : (jumpProjection (r := r) (m := 1) (singleP (padding n a)))ᴴ =
      jumpProjection (r := r) (m := 1) (singleP (padding n a)) := by
    rw [hQbd, bd_conjTranspose, hPh]
  have hQQ : jumpProjection (r := r) (m := 1) (singleP (padding n a)) *
      jumpProjection (r := r) (m := 1) (singleP (padding n a)) =
      jumpProjection (r := r) (m := 1) (singleP (padding n a)) := by
    rw [hQbd, bd_mul, hPP]
  have h1Q : (1 - jumpProjection (r := r) (m := 1) (singleP (padding n a)))ᴴ *
      (1 - jumpProjection (r := r) (m := 1) (singleP (padding n a))) =
      1 - jumpProjection (r := r) (m := 1) (singleP (padding n a)) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQQ]
    abel
  refine ⟨hp_smul _ (hp_sub hp_one (hQbd ▸ hp_bd _)), ?_⟩
  unfold spectral
  refine (norm_smul_le _ _).trans ?_
  rw [Complex.norm_I, one_mul]
  exact norm_le_one_of_proj _ h1Q

end facts

/-! ### The numerical estimate -/

lemma numeric (τ : ℝ) (hτ : 0 ≤ τ) (q : ℕ) (hq : 16 * Real.exp 1 ^ 2 * (1+τ) ≤ q) :
    (1/2 * (((1 + 2 * (Real.exp (3/2) * Real.sqrt (τ / q)))^2 - 1) +
      ((1 + 2 * (Real.exp (3/2) * Real.sqrt (τ / q)))^4 - 1)))^q ≤
      (176 * Real.exp 1 * Real.sqrt (τ/q))^q := by
  have he1 : (1:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have he0 : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
  have he2 : (1:ℝ) ≤ Real.exp 1 ^ 2 := one_le_pow₀ he1
  have hq0 : (0:ℝ) < q := by nlinarith
  have hτq : 16 * Real.exp 1 ^ 2 * τ ≤ q := by nlinarith
  have hhalf : Real.exp (1/2) ≤ 2 := by
    have h1 : Real.exp (1/2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
    nlinarith [Real.exp_pos (1/2)]
  have h32 : Real.exp (3/2) = Real.exp 1 * Real.exp (1/2) := by
    rw [← Real.exp_add]; norm_num
  have hs0 := Real.sqrt_nonneg (τ / q)
  have hsq : Real.sqrt (τ / q) ≤ 1 / (4 * Real.exp 1) := by
    have h1 : τ / q ≤ (1 / (4 * Real.exp 1))^2 := by
      rw [div_pow, one_pow, mul_pow, div_le_div_iff₀ hq0 (by positivity)]
      nlinarith
    calc Real.sqrt (τ / q) ≤ Real.sqrt ((1 / (4 * Real.exp 1))^2) := Real.sqrt_le_sqrt h1
      _ = 1 / (4 * Real.exp 1) := Real.sqrt_sq (by positivity)
  obtain ⟨y, hy⟩ : ∃ y, y = Real.exp (3/2) * Real.sqrt (τ / q) := ⟨_, rfl⟩
  rw [← hy]
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy2 : y ≤ 2 * Real.exp 1 * Real.sqrt (τ / q) := by
    rw [hy, h32]
    calc Real.exp 1 * Real.exp (1/2) * Real.sqrt (τ / q)
        = (Real.exp 1 * Real.sqrt (τ / q)) * Real.exp (1/2) := by ring
      _ ≤ (Real.exp 1 * Real.sqrt (τ / q)) * 2 :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = 2 * Real.exp 1 * Real.sqrt (τ / q) := by ring
  have hyh : 2 * y ≤ 1 := by
    have : 2 * Real.exp 1 * Real.sqrt (τ / q) ≤ 2 * Real.exp 1 * (1 / (4 * Real.exp 1)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    rw [show 2 * Real.exp 1 * (1 / (4 * Real.exp 1)) = 1/2 by field_simp; ring] at this
    linarith
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * y := ⟨_, rfl⟩
  rw [← hx]
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx]; exact hyh
  have hx2 : x^2 ≤ x := by nlinarith
  have hx3 : x^3 ≤ x := by nlinarith
  have hx4 : x^4 ≤ x := by nlinarith
  have hexp : (1 + x)^2 - 1 + ((1 + x)^4 - 1) = 6*x + 7*x^2 + 4*x^3 + x^4 := by ring
  have hβ0 : 0 ≤ 1/2 * (((1 + x)^2 - 1) + ((1 + x)^4 - 1)) := by
    rw [hexp]; positivity
  have hβ1 : 1/2 * (((1 + x)^2 - 1) + ((1 + x)^4 - 1)) ≤
      176 * Real.exp 1 * Real.sqrt (τ / q) := by
    rw [hexp]
    have h18 : 1/2 * (6*x + 7*x^2 + 4*x^3 + x^4) ≤ 9 * x := by nlinarith
    have h36 : 9 * x ≤ 36 * Real.exp 1 * Real.sqrt (τ / q) := by rw [hx]; nlinarith
    have h176 : 36 * Real.exp 1 * Real.sqrt (τ / q) ≤ 176 * Real.exp 1 * Real.sqrt (τ / q) := by
      have : 0 ≤ Real.exp 1 * Real.sqrt (τ / q) := by positivity
      nlinarith
    linarith
  exact pow_le_pow_left₀ hβ0 hβ1 q

end P17

open P17 in
theorem solution (n a : ℕ) (ha : n ≤ a) (L : Op (Bits n)) (α : ℝ)
    (O : Op (Bits a)) (hA : exactAccess L α O (padding n a) (padding n a))
    (τ : ℝ) (hτ : 0 ≤ τ) (q r : ℕ)
    (hq : 16 * Real.exp 1 ^ 2 * (1+τ) ≤ q) (hr : 4*q ≤ r) :
    let R := singleRotation (padding n a) (padding n a) (τ/r)
    let A := privateRotation (r := r) R *
      restrictedOracle (r := r) (m := 1) (oracleLift O)
    spectral ((annihilate A)^q) ≤
      (176 * Real.exp 1 * Real.sqrt (τ/q))^q := by
  intro R A
  have he1 : (1:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have he2 : (1:ℝ) ≤ Real.exp 1 ^ 2 := one_le_pow₀ he1
  have hq16 : (16:ℝ) ≤ q := by nlinarith
  have hq0 : (0:ℝ) < q := by linarith
  have hqn : 0 < q := by exact_mod_cast hq0
  have hrn : 0 < r := by omega
  have hr0 : (0:ℝ) < r := by exact_mod_cast hrn
  have hδ0 : 0 ≤ τ / r := div_nonneg hτ hr0.le
  have hδ1 : τ / r ≤ 1/2 := by
    rw [div_le_iff₀ hr0]
    have h4 : (4 * q : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  have h14 := lemma_14 n a r hrn ha L α O hA (τ / r) hδ0 hδ1
  have h16 := lemma_16 n a r hrn ha L α O hA (τ / r) hδ0 hδ1
  obtain ⟨_, _, h14c, _⟩ := h14
  obtain ⟨_, hann, _⟩ := h16
  obtain ⟨_, ⟨hO1, hO2⟩, _, hBout, _⟩ := hA
  have hU := hpc_U (r := r) O hO1 hO2
  have hB := HPc_mul (hpc_IQ (r := r) hBout) hU
  -- the decomposition A = B + E
  have hAeq : A = (Complex.I • (1 - jumpProjection (r := r) (m := 1) (singleP (padding n a)))) *
      restrictedOracle (r := r) (m := 1) (oracleLift O) +
      (((-Complex.I) • singleDeltaR (padding n a) (τ / r)) *
        restrictedOracle (r := r) (m := 1) (oracleLift O) +
      ((-Complex.I) • singleDeltaJ (padding n a) (padding n a) (τ / r)) *
        restrictedOracle (r := r) (m := 1) (oracleLift O)) := by
    show privateRotation (r := r) (singleRotation (padding n a) (padding n a) (τ / r)) *
      restrictedOracle (r := r) (m := 1) (oracleLift O) = _
    rw [h14c]
    simp only [smul_sub, Matrix.sub_mul, neg_smul, Matrix.neg_mul]
    abel
  have hy0 : 0 ≤ Real.exp (3/2) * Real.sqrt (τ / q) := by positivity
  have hbound : ∀ (σ : List Bool) (D : ℕ → Op (Valid r 1 (Sum (Bits a) (Bits a)))),
      (∀ i ≤ σ.length, HPc (D i)) → q ≤ σ.length → σ.length ≤ 4*q →
      spectral (singleWord (padding n a) (padding n a) (τ / r) σ D) ≤
        (Real.exp (3/2) * Real.sqrt (τ / q))^σ.length := by
    intro σ D hD h1 h2
    have h15 := lemma_15 n a r ha hrn (τ / r) hδ0 hδ1 σ D (fun i hi => hD i hi)
    obtain ⟨hb, _, _⟩ := h15
    refine hb.trans ?_
    have hc := List.count_false_add_count_true σ
    have := real_bound τ hτ q r (σ.count false) (σ.count true) hq hr (by omega) (by omega)
    rw [hc] at this
    exact this
  have hWS := WS.Rpow (n := n) (a := a) (r := r) (δ := τ / r)
    (y := Real.exp (3/2) * Real.sqrt (τ / q)) hy0 hB hU hann q
  have hmain := WS.bound hbound hWS le_rfl le_rfl
  rw [hAeq]
  exact hmain.trans (numeric τ hτ q hq)
