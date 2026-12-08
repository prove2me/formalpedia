-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P57.rage_contains_mps_wgs_products
-- status  : ACCEPTED   (prove)
-- author  : @sattath
-- created : 2026-12-08T07:16:02.580895+00:00
-- url     : https://prove2.me/submissions/b94ee247-456b-4142-ab98-e600a4b403b7

-- Proved automatically by prove2me-at-weekly-reset (https://github.com/sattath/prove2me-at-weekly-reset), an unattended Claude Code agent.
import Definitions.hex_c3.hex_a2.Def_QAlgorithms_Papers_Independent_Intakethird100_P57

noncomputable section

open scoped ComplexConjugate Matrix

open QAlgorithms.Papers.Independent.Intakethird100.P57

attribute [local instance] Classical.propDecidable

lemma rage_graphOp_empty (N : ℕ) :
    graphOp (emptyPhaseGraph N).weight = (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
  unfold graphOp
  have : (fun b : Fin N → Bool => Complex.exp (Complex.I * (graphAngle (emptyPhaseGraph N).weight b : ℂ)))
      = fun _ => 1 := by
    funext b; simp [graphAngle, emptyPhaseGraph]
  rw [this]; exact Matrix.diagonal_one

lemma rage_productOp_one (N : ℕ) :
    productOp (fun _ : Fin N => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a b
  simp only [productOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · have : ∃ k, a k ≠ b k := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨k, hk⟩ := this
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma one_one_prod (l : List (Matrix (Fin 1) (Fin 1) ℂ)) :
    l.prod 0 0 = (l.map fun M => M 0 0).prod := by
  induction l with
  | nil => simp
  | cons M l ih =>
    simp only [List.prod_cons, List.map_cons]
    rw [Matrix.mul_apply, Fin.sum_univ_one, ih]

lemma traceMPS_product {N : ℕ} (r : Fin N → Bool → ℂ) :
    traceMPS (productTensors r) = productVec r := by
  unfold traceMPS productVec
  congr 1
  funext b
  rw [Matrix.trace_fin_one, one_one_prod, List.map_ofFn, List.prod_ofFn]
  simp [productTensors]

lemma diag_list_prod {m : ℕ} (l : List (Fin m → ℂ)) :
    (l.map Matrix.diagonal).prod = Matrix.diagonal (l.prod) := by
  induction l with
  | nil => simp
  | cons d l ih => simp [List.prod_cons, ih, Matrix.diagonal_mul_diagonal]

lemma traceMPS_diagonal {N m : ℕ} (hN : 1 ≤ N) (c : Fin m → ℂ)
    (r : Fin m → Fin N → Bool → ℂ) :
    traceMPS (diagonalTensors c r) = ∑ t, c t • productVec (r t) := by
  unfold traceMPS
  ext b
  have h1 : (List.ofFn fun k => diagonalTensors c r k (b k)) =
      (List.ofFn fun k => fun t => (if k.val = 0 then c t else 1) * r t k (b k)).map
        Matrix.diagonal := by
    rw [List.map_ofFn]; rfl
  simp only [h1, diag_list_prod, Matrix.trace_diagonal, List.prod_ofFn, Finset.prod_apply]
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, productVec]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single (⟨0, hN⟩ : Fin N)]
  · simp
  · intro k _ hk
    have : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [this]
  · simp

theorem solution {N D : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D)
    (A : Tensors N D) (G : PhaseGraph N) (V : Fin N → Matrix.unitaryGroup Bool ℂ) :
    rage A (emptyPhaseGraph N) (fun _ => 1) = traceMPS A ∧
    rage (productTensors (plusFactors N)) G V =
      enhance G V (productVec (plusFactors N)) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ (c : Fin m → ℂ)
      (r : Fin m → Fin N → Bool → ℂ),
      rage (diagonalTensors c r) G V = enhance G V (∑ t, c t • productVec (r t))) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold rage enhance
    have h1 : (productOp fun k : Fin N => ((fun _ => (1 : Matrix.unitaryGroup Bool ℂ)) k :
        Matrix Bool Bool ℂ)) = 1 := by
      simpa using rage_productOp_one N
    rw [h1, rage_graphOp_empty]
    simp [QAlgorithms.act]
  · unfold rage; rw [traceMPS_product]
  · intro m _ c r
    unfold rage; rw [traceMPS_diagonal hN]
