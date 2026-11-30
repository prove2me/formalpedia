-- Prove2me | solution 1 for LindbladTolerant.Testing.ideal_algorithm_success
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:26:45.195513+00:00
-- url     : https://prove2.me/submissions/75f3c933-7081-487d-a996-fb3e619a7839

import Definitions.hex_17.hex_d4.Def_LindbladTolerant_Testing_ideal_algorithm
import Theorems.hex_ed.hex_2b.Thm_LindbladTolerant_Testing_rate_state_identity
import Theorems.hex_12.hex_8b.Thm_LindbladTolerant_Testing_jump_state_locality_bounds
import Theorems.hex_5c.hex_7f.Thm_LindbladTolerant_Testing_strength_bounds
import Theorems.hex_52.hex_89.Thm_LindbladTolerant_Testing_functional_copy_upper_bound
import Theorems.hex_bf.hex_ac.Thm_LindbladTolerant_Testing_canonical_jump_block
import Theorems.hex_b2.hex_3c.Thm_LindbladTolerant_Testing_upper_parameter_bounds

set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open scoped BigOperators Matrix

namespace LindbladTolerant.Testing.IDL
open LindbladTolerant.Testing

lemma successCount_eq {M : ℕ} (f : Fin M → Bool) :
    (successCount f : ℝ) = ∑ j, (if f j then (1:ℝ) else 0) := by
  unfold successCount
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : f j <;> simp [h]

lemma successCount_cons {M : ℕ} (b : Bool) (f : Fin M → Bool) :
    (successCount (Fin.cons b f : Fin (M+1) → Bool) : ℝ) =
      (if b then (1:ℝ) else 0) + successCount f := by
  rw [successCount_eq, successCount_eq, Fin.sum_univ_succ]
  simp

lemma flagsWeight_cons {M : ℕ} (p : ℝ) (b : Bool) (f : Fin M → Bool) :
    flagsWeight p (Fin.cons b f : Fin (M+1) → Bool) =
      (if b then p else 1 - p) * flagsWeight p f := by
  unfold flagsWeight
  rw [Fin.prod_univ_succ]
  simp

lemma flagsWeight_nonneg {M : ℕ} (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Fin M → Bool) :
    0 ≤ flagsWeight p f := by
  unfold flagsWeight
  refine Finset.prod_nonneg fun j _ => ?_
  split_ifs <;> linarith

lemma sum_flags_succ {M : ℕ} (p : ℝ) (F : ℝ → ℝ) :
    ∑ f : Fin (M+1) → Bool, flagsWeight p f * F (successCount f) =
      (1 - p) * ∑ f : Fin M → Bool, flagsWeight p f * F (successCount f) +
      p * ∑ f : Fin M → Bool, flagsWeight p f * F (successCount f + 1) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hc : ∀ (b : Bool) (y : Fin M → Bool),
      (Fin.consEquiv fun _ => Bool) (b, y) = (Fin.cons b y : Fin (M+1) → Bool) := fun _ _ => rfl
  simp only [hc, flagsWeight_cons, successCount_cons]
  simp only [if_true, Bool.false_eq_true, if_false, zero_add, Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun f _ => ?_ <;> ring_nf

lemma moments (p : ℝ) : ∀ M : ℕ,
    ∑ f : Fin M → Bool, flagsWeight p f = 1 ∧
    ∑ f : Fin M → Bool, flagsWeight p f * (successCount f : ℝ) = M * p ∧
    ∑ f : Fin M → Bool, flagsWeight p f * (successCount f : ℝ)^2 =
      M * p * (1 - p) + (M * p)^2 := by
  intro M
  induction M with
  | zero =>
    simp [flagsWeight, successCount]
  | succ M ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e0 := sum_flags_succ (M := M) p (fun _ => 1)
    have e1 := sum_flags_succ (M := M) p (fun x => x)
    have e2 := sum_flags_succ (M := M) p (fun x => x^2)
    simp only [mul_one] at e0
    have a1 : ∑ f : Fin M → Bool, flagsWeight p f * ((successCount f : ℝ) + 1) = M * p + 1 := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, h0, h1]
    have a2 : ∑ f : Fin M → Bool, flagsWeight p f * ((successCount f : ℝ) + 1)^2 =
        M * p * (1 - p) + (M * p)^2 + 2 * (M * p) + 1 := by
      have : ∀ f : Fin M → Bool, flagsWeight p f * ((successCount f : ℝ) + 1)^2 =
          flagsWeight p f * (successCount f : ℝ)^2 + 2 * (flagsWeight p f * successCount f) +
            flagsWeight p f := fun f => by ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, h2]
    refine ⟨?_, ?_, ?_⟩
    · rw [e0, h0]; ring
    · rw [e1, h1, a1]; push_cast; ring
    · rw [e2, h2, a2]; push_cast; ring

lemma variance (p : ℝ) (M : ℕ) :
    ∑ f : Fin M → Bool, flagsWeight p f * ((successCount f : ℝ) - M * p)^2 =
      M * p * (1 - p) := by
  obtain ⟨h0, h1, h2⟩ := moments p M
  have : ∀ f : Fin M → Bool, flagsWeight p f * ((successCount f : ℝ) - M * p)^2 =
      flagsWeight p f * (successCount f : ℝ)^2 - 2 * (M * p) * (flagsWeight p f * successCount f) +
        (M * p)^2 * flagsWeight p f := fun f => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, h1, h2]
  ring

/-- Chebyshev lower bound. -/
lemma cheb {M : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : (Fin M → Bool) → ℝ)
    (θ c : ℝ) (hc : 0 < c) (hθ : 0 ≤ θ) (hφ0 : ∀ f, 0 ≤ φ f)
    (hgood : ∀ f, |(successCount f : ℝ) - M * p| ≤ c → θ ≤ φ f) :
    θ * (1 - M * p * (1 - p) / c^2) ≤ ∑ f, flagsWeight p f * φ f := by
  have hpt : ∀ f : Fin M → Bool,
      flagsWeight p f * (θ * (1 - ((successCount f : ℝ) - M * p)^2 / c^2)) ≤
        flagsWeight p f * φ f := by
    intro f
    refine mul_le_mul_of_nonneg_left ?_ (flagsWeight_nonneg p hp0 hp1 f)
    by_cases hg : |(successCount f : ℝ) - M * p| ≤ c
    · have := hgood f hg
      have : 0 ≤ ((successCount f : ℝ) - M * p)^2 / c^2 := by positivity
      nlinarith
    · push Not at hg
      have hsq : c^2 < ((successCount f : ℝ) - M * p)^2 := by
        rw [← sq_abs ((successCount f : ℝ) - M * p)]
        exact pow_lt_pow_left₀ hg hc.le (by norm_num)
      have : 1 < ((successCount f : ℝ) - M * p)^2 / c^2 := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have := hφ0 f
      nlinarith
  have hsum := Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) => hpt f)
  have hl : ∑ f : Fin M → Bool, flagsWeight p f * (θ * (1 - ((successCount f : ℝ) - M * p)^2 / c^2)) =
      θ * (1 - M * p * (1 - p) / c^2) := by
    have : ∀ f : Fin M → Bool,
        flagsWeight p f * (θ * (1 - ((successCount f : ℝ) - M * p)^2 / c^2)) =
          θ * flagsWeight p f - (θ / c^2) * (flagsWeight p f * ((successCount f : ℝ) - M * p)^2) :=
      fun f => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, (moments p M).1, variance]
    ring
  linarith

section PSD
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma tr_gram_nonneg (B : Matrix κ ι ℂ) (σ : Matrix ι ι ℂ) (hσ : σ.PosSemidef) :
    0 ≤ ((Bᴴ * B) * σ).trace.re := by
  have h := (hσ.mul_mul_conjTranspose_same B).trace_nonneg
  have e : ((Bᴴ * B) * σ).trace = (B * σ * Bᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [e]
  exact (Complex.le_def.mp h).1

lemma tr_proj_nonneg [DecidableEq ι] (E σ : Matrix ι ι ℂ) (hE : Eᴴ = E) (hEE : E * E = E)
    (hσ : σ.PosSemidef) : 0 ≤ (E * σ).trace.re := by
  have : E = Eᴴ * E := by rw [hE, hEE]
  rw [this]
  exact tr_gram_nonneg E σ hσ

end PSD

lemma prodForm {m : ℕ} (e : Fin m → Matrix Bool Bool ℂ) (he : ∀ i, (e i)ᴴ = e i)
    (hee : ∀ i, e i * e i = e i) :
    (Matrix.of (fun x y : Fin m → Bool => ∏ i, e i (x i) (y i)))ᴴ =
        Matrix.of (fun x y : Fin m → Bool => ∏ i, e i (x i) (y i)) ∧
      Matrix.of (fun x y : Fin m → Bool => ∏ i, e i (x i) (y i)) *
        Matrix.of (fun x y : Fin m → Bool => ∏ i, e i (x i) (y i)) =
        Matrix.of (fun x y : Fin m → Bool => ∏ i, e i (x i) (y i)) := by
  constructor
  · ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := congrFun (congrFun (he i) (x i)) (y i)
    rw [Matrix.conjTranspose_apply] at this
    exact this
  · ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h1 : ∀ z : Fin m → Bool, (∏ i, e i (x i) (z i)) * (∏ i, e i (z i) (y i)) =
        ∏ i, (e i (x i) (z i) * e i (z i) (y i)) := fun z => by
      rw [Finset.prod_mul_distrib]
    simp only [h1]
    rw [← Fintype.prod_sum (fun i b => e i (x i) b * e i b (y i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := congrFun (congrFun (hee i) (x i)) (y i)
    rw [Matrix.mul_apply] at this
    exact this

lemma site (c : Fin 3) (sb : Bool) :
    (Matrix.of (fun a b : Bool => ((if a = b then (1:ℂ) else 0) +
      (sign sb : ℂ) * onePauli ⟨c.val+1, by omega⟩ a b) / 2))ᴴ =
      Matrix.of (fun a b : Bool => ((if a = b then (1:ℂ) else 0) +
      (sign sb : ℂ) * onePauli ⟨c.val+1, by omega⟩ a b) / 2) ∧
    Matrix.of (fun a b : Bool => ((if a = b then (1:ℂ) else 0) +
      (sign sb : ℂ) * onePauli ⟨c.val+1, by omega⟩ a b) / 2) *
    Matrix.of (fun a b : Bool => ((if a = b then (1:ℂ) else 0) +
      (sign sb : ℂ) * onePauli ⟨c.val+1, by omega⟩ a b) / 2) =
      Matrix.of (fun a b : Bool => ((if a = b then (1:ℂ) else 0) +
      (sign sb : ℂ) * onePauli ⟨c.val+1, by omega⟩ a b) / 2) := by
  fin_cases c <;> cases sb <;> constructor <;> ext a b <;> cases a <;> cases b <;>
    simp [onePauli, sign, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    ring_nf <;> simp [Complex.ext_iff] <;> norm_num

section W
variable {n : ℕ}

lemma bellWeight_nonneg (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef) (p : Pauli n) :
    0 ≤ bellWeight σ p := by
  unfold bellWeight
  set v := ket (pauliMatrix p)
  have : outer v v = (Matrix.of (fun (_ : Unit) j => star (v j)))ᴴ *
      Matrix.of (fun (_ : Unit) j => star (v j)) := by
    ext i j
    simp [outer, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [this]
  exact tr_gram_nonneg _ σ hσ

lemma swap_herm {I : Type*} [Fintype I] [DecidableEq I] :
    (swapMatrix : Op (I × I))ᴴ = swapMatrix := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [swapMatrix, Matrix.conjTranspose_apply]
  by_cases h : a = d ∧ b = c
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h' : ¬ (c = b ∧ d = a) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    simp [h, h']

lemma swap_sq {I : Type*} [Fintype I] [DecidableEq I] :
    (swapMatrix : Op (I × I)) * swapMatrix = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, a)]
  · simp only [swapMatrix, Matrix.one_apply, Prod.mk.injEq, and_self, if_true, one_mul]
    by_cases h : b = d ∧ a = c
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h' : ¬ (a = c ∧ b = d) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [h, h']
  · intro ⟨x, y⟩ _ hne
    have : ¬ (a = y ∧ b = x) := by
      rintro ⟨rfl, rfl⟩; exact hne rfl
    simp [swapMatrix, this]
  · simp

lemma swapWeight_nonneg (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef) (b : Bool) :
    0 ≤ swapWeight σ b := by
  unfold swapWeight
  have hk : (Matrix.kronecker σ σ).PosSemidef := hσ.kronecker hσ
  apply tr_proj_nonneg _ _ _ _ hk
  · cases b <;> simp [sign, Matrix.conjTranspose_add, swap_herm]
  · have hS := swap_sq (I := Qubits n × Qubits n)
    cases b <;>
      simp only [sign, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hS, smul_add, smul_smul, Bool.false_eq_true, if_true,
        if_false] <;> push_cast <;> module

lemma traceSystem_psd {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (σ : Op (I × J)) (hσ : σ.PosSemidef) : (traceSystem σ).PosSemidef := by
  have : traceSystem σ = ∑ a : I, σ.submatrix (fun i => (a, i)) (fun i => (a, i)) := by
    ext i j
    simp [traceSystem, Matrix.sum_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ fun a _ => hσ.submatrix _

lemma recordWeight_nonneg (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef)
    (s : Finset (Fin n)) (r : ProductRecord n) : 0 ≤ recordWeight σ s r := by
  unfold recordWeight
  split_ifs
  · refine mul_nonneg (by positivity) ?_
    let e : Fin n → Matrix Bool Bool ℂ := fun i => Matrix.of (fun a b : Bool =>
      if i ∈ s then ((if a = b then (1:ℂ) else 0) +
        (sign (r.2 i) : ℂ) * onePauli ⟨(r.1 i).val+1, by omega⟩ a b) / 2
      else if a = b then 1 else 0)
    have hE : recordEffect s r = Matrix.of (fun x y : Fin n → Bool => ∏ i, e i (x i) (y i)) := by
      ext x y; rfl
    have he : ∀ i, (e i)ᴴ = e i ∧ e i * e i = e i := by
      intro i
      by_cases hi : i ∈ s
      · have := site (r.1 i) (r.2 i)
        simp only [e, hi, if_true]
        exact this
      · have : e i = 1 := by
          ext a b; simp [e, hi, Matrix.one_apply]
        rw [this]; simp
    obtain ⟨h1, h2⟩ := prodForm e (fun i => (he i).1) (fun i => (he i).2)
    rw [hE]
    exact tr_proj_nonneg _ _ h1 h2 (traceSystem_psd σ hσ)
  · exact le_rfl

lemma estimatorWeight_nonneg (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef)
    (k : ℕ) (δ : ℝ) (x : EstimatorSample n k δ) : 0 ≤ estimatorWeight σ k δ x := by
  unfold estimatorWeight discoveryWeight recordsWeight
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_
  · exact Finset.prod_nonneg fun j _ => bellWeight_nonneg σ hσ _
  · exact Finset.prod_nonneg fun j _ => recordWeight_nonneg σ hσ _ _
  · exact Finset.prod_nonneg fun j _ => swapWeight_nonneg σ hσ _

lemma estProb_nonneg (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef)
    (k : ℕ) (δ : ℝ) (E : ℝ → Prop) : 0 ≤ estimatorProbability σ k δ E := by
  unfold estimatorProbability
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact estimatorWeight_nonneg σ hσ k δ x
  · exact le_rfl

lemma estProb_mono (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef)
    (k : ℕ) (δ : ℝ) (E1 E2 : ℝ → Prop)
    (h : ∀ x : EstimatorSample n k δ, E1 (estimatorValue k δ x) → E2 (estimatorValue k δ x)) :
    estimatorProbability σ k δ E1 ≤ estimatorProbability σ k δ E2 := by
  unfold estimatorProbability
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h1 : E1 (estimatorValue k δ x)
  · rw [if_pos h1, if_pos (h x h1)]
  · rw [if_neg h1]
    split_ifs
    · exact estimatorWeight_nonneg σ hσ k δ x
    · exact le_rfl

end W

end LindbladTolerant.Testing.IDL

namespace LindbladTolerant.Testing.IDL

lemma sqrt_lip (h h' : ℝ) (h0 : 0 ≤ h) (h0' : 0 ≤ h') :
    |Real.sqrt (1+h) - Real.sqrt (1+h')| ≤ |h - h'| / 2 := by
  have hu := Real.sq_sqrt (show (0:ℝ) ≤ 1 + h by linarith)
  have hv := Real.sq_sqrt (show (0:ℝ) ≤ 1 + h' by linarith)
  have hu1 : 1 ≤ Real.sqrt (1+h) := by
    nlinarith [Real.sqrt_nonneg (1+h)]
  have hv1 : 1 ≤ Real.sqrt (1+h') := by
    nlinarith [Real.sqrt_nonneg (1+h')]
  set u := Real.sqrt (1+h)
  set v := Real.sqrt (1+h')
  have key : (u - v) * (u + v) = h - h' := by nlinarith
  rw [abs_le]
  have ha := le_abs_self (h - h')
  have hb := neg_abs_le (h - h')
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ u + v by linarith)
      (show 0 ≤ -(u - v) - |h - h'| / 2 by linarith)]
  · by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ u + v by linarith)
      (show 0 ≤ (u - v) - |h - h'| / 2 by linarith)]

lemma sqrt_close (h h' δ : ℝ) (h0 : 0 ≤ h) (h0' : 0 ≤ h') (hd : |h - h'| ≤ δ) :
    Real.sqrt (1+h) ≤ Real.sqrt (1+h') + δ/2 ∧ Real.sqrt (1+h') - δ/2 ≤ Real.sqrt (1+h) := by
  have := (sqrt_lip h h' h0 h0').trans (by linarith : |h - h'| / 2 ≤ δ / 2)
  rw [abs_le] at this
  constructor <;> linarith [this.1, this.2]

lemma yes_arith (e1 e2 q Γ hs h est a δ : ℝ) (he12 : e1 < e2)
    (h0 : 0 ≤ h) (hs0 : 0 ≤ hs) (hsq : Real.sqrt (1+h) ≤ q) (hΓ0 : 0 ≤ Γ)
    (hΓ : Γ * Real.sqrt (1+hs) ≤ e1) (hΓ2 : Γ ≤ e2) (hest : est ≤ Γ + a)
    (ha0 : 0 ≤ a) (hδ0 : 0 ≤ δ) (haq : a * q = (e2 - e1)/16) (hδ : e2 * δ = (e2 - e1)/32)
    (hd : |h - hs| ≤ δ) : est * Real.sqrt (1+h) ≤ (e1+e2)/2 := by
  obtain ⟨c1, -⟩ := sqrt_close h hs δ h0 hs0 hd
  have hs : 0 ≤ Real.sqrt (1+h) := Real.sqrt_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hest hs
  have h3 := mul_le_mul_of_nonneg_left c1 hΓ0
  have h4 := mul_le_mul_of_nonneg_right hΓ2 (show 0 ≤ δ/2 by linarith)
  have h5 := mul_le_mul_of_nonneg_left hsq ha0
  nlinarith

lemma no_arith (e1 e2 q Γ hs h est a δ : ℝ) (he12 : e1 < e2)
    (h0 : 0 ≤ h) (hs0 : 0 ≤ hs) (hsq : Real.sqrt (1+h) ≤ q) (hΓa : 0 ≤ Γ - a)
    (hΓ : e2 ≤ Γ * Real.sqrt (1+hs)) (hΓ2 : Γ ≤ 4 * e2) (hest : Γ - a ≤ est)
    (ha0 : 0 ≤ a) (hδ0 : 0 ≤ δ) (haq : a * q = (e2 - e1)/16) (hδ : e2 * δ = (e2 - e1)/32)
    (hd : |h - hs| ≤ δ) : (e1+e2)/2 < est * Real.sqrt (1+h) := by
  obtain ⟨-, c2⟩ := sqrt_close h hs δ h0 hs0 hd
  have hs : 0 ≤ Real.sqrt (1+h) := Real.sqrt_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hest hs
  have hΓ0 : 0 ≤ Γ := by linarith
  have h3 := mul_le_mul_of_nonneg_left c2 hΓ0
  have h4 := mul_le_mul_of_nonneg_right hΓ2 (show 0 ≤ δ/2 by linarith)
  have h5 := mul_le_mul_of_nonneg_left hsq ha0
  nlinarith

lemma cheb_arith (V Γ T q R e2 Δ : ℝ) (hV : V ≤ Γ * T) (hΓ : Γ ≤ 4 * e2)
    (hT : 0 < T) (hq : 1 ≤ q) (he2 : 0 < e2) (hΔ : 0 < Δ) (hTR : T * e2 = 32 * q^2 * R)
    (hR : (32 * e2 / Δ)^2 ≤ R) : V / (T * (Δ / (16 * q)))^2 ≤ 1/32 := by
  have hq0 : 0 < q := by linarith
  have h1 : 1024 * e2^2 ≤ R * Δ^2 := by
    have : (32 * e2 / Δ)^2 * Δ^2 = 1024 * e2^2 := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_right hR (sq_nonneg Δ)]
  have h2 : 32768 * q^2 * e2^2 ≤ T * e2 * Δ^2 := by rw [hTR]; nlinarith [sq_nonneg q]
  have h3 : 32768 * q^2 * e2 ≤ T * Δ^2 := by
    by_contra hc; push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc he2]
  have e : (T * (Δ / (16 * q)))^2 = T^2 * Δ^2 / (256 * q^2) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  rw [show 1/32 * (T^2 * Δ^2 / (256 * q^2)) = T^2 * Δ^2 / (8192 * q^2) by ring]
  rw [le_div_iff₀ (by positivity)]
  have h4 : V * (8192 * q^2) ≤ Γ * T * (8192 * q^2) :=
    mul_le_mul_of_nonneg_right hV (by positivity)
  have h5 : Γ * T * (8192 * q^2) ≤ 4 * e2 * T * (8192 * q^2) := by
    have := mul_le_mul_of_nonneg_right hΓ (show 0 ≤ T * (8192 * q^2) by positivity)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hT.le]

lemma cheb_arith2 (V Γ T q R e2 : ℝ) (hV : V ≤ Γ * T) (hΓ : 4 * e2 < Γ)
    (hT : 0 < T) (hq : 1 ≤ q) (he2 : 0 < e2) (hTR : T * e2 = 32 * q^2 * R)
    (hR : 1 ≤ R) : V / (T * (Γ / 2))^2 ≤ 1/32 := by
  have hΓ0 : 0 < Γ := by linarith
  have h1 : 128 ≤ T * Γ := by
    have : 4 * (T * e2) ≤ T * Γ := by nlinarith
    rw [hTR] at this
    nlinarith [mul_le_mul hq hq zero_le_one (by linarith : (0:ℝ) ≤ q)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ Γ * T by positivity)]

lemma final_arith (S X : ℝ) (hS : 99/100 * (1 - X) ≤ S) (hX : X ≤ 1/32) :
    1 - (1/32 + 1/100) ≤ S := by linarith

end LindbladTolerant.Testing.IDL

namespace LindbladTolerant.Testing.IDL
open LindbladTolerant.Testing

section G
variable {n : ℕ}

lemma C_psd {k : ℕ} (hn : 1 ≤ n) (g : Super (Qubits n) (Qubits n)) (hl : LocalGenerator k g) :
    (canonicalC g).PosSemidef := by
  obtain ⟨r, hr, -⟩ := hl
  subst hr
  rw [← (canonical_jump_block hn r).2.1]
  unfold representationC
  exact Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_vecMulVec_self_star _

lemma rate_nonneg' {k : ℕ} (hn : 1 ≤ n) (g : Super (Qubits n) (Qubits n))
    (hl : LocalGenerator k g) : 0 ≤ rate g := by
  have h := (C_psd hn g hl).trace_nonneg
  exact (Complex.le_def.mp h).1

lemma cond_psd {k : ℕ} (hn : 1 ≤ n) (g : Super (Qubits n) (Qubits n))
    (hl : LocalGenerator k g) : (idealConditional g).PosSemidef := by
  unfold idealConditional
  split_ifs with hp
  · unfold jumpState
    refine (C_psd hn g hl).smul ?_
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hp.le)
  · exact Matrix.PosSemidef.zero

lemma D_zero {k : ℕ} (hn : 1 ≤ n) (g : Super (Qubits n) (Qubits n))
    (hl : LocalGenerator k g) (h0 : rate g = 0) : frobenius (canonicalD g) = 0 := by
  have hC := C_psd hn g hl
  have htr : (canonicalC g).trace = 0 := by
    have h := Complex.le_def.mp hC.trace_nonneg
    apply Complex.ext
    · simpa [rate] using h0
    · simpa using h.2.symm
  have hC0 : canonicalC g = 0 := hC.trace_eq_zero_iff.mp htr
  unfold canonicalD canonicalA
  rw [hC0]
  simp [inverseChoi, leftRight, traceSystem, frobenius]

lemma fdp_nonneg {M k : ℕ} (e1 e2 : ℝ) (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef)
    (f : Fin M → Bool) (yes : Bool) : 0 ≤ flagDecisionProbability k e1 e2 σ f yes := by
  simp only [flagDecisionProbability]
  split_ifs <;> first | exact estProb_nonneg σ hσ _ _ _ | norm_num

end G

lemma q_facts (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ qConstant k ∧ ∀ h : ℝ, h ≤ functionalBound k → Real.sqrt (1+h) ≤ qConstant k := by
  have hB : 1 ≤ functionalBound k := by
    unfold functionalBound
    have : (2:ℝ) ≤ 2^k := by
      calc (2:ℝ) = 2^1 := by norm_num
        _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  constructor
  · unfold qConstant
    have := Real.sq_sqrt (show (0:ℝ) ≤ 1 + functionalBound k by linarith)
    nlinarith [Real.sqrt_nonneg (1 + functionalBound k)]
  · intro h hh
    unfold qConstant
    exact Real.sqrt_le_sqrt (by linarith)

lemma M_facts (k : ℕ) (bound e1 e2 : ℝ) :
    (1:ℝ) ≤ attemptCount k bound e1 e2 ∧
      2 * bound * totalTime k e1 e2 ≤ attemptCount k bound e1 e2 := by
  have h : max 1 (max (2*bound*totalTime k e1 e2) (32*bound^2*(totalTime k e1 e2)^2)) ≤
      (attemptCount k bound e1 e2 : ℝ) := by
    unfold attemptCount; exact Nat.le_ceil _
  exact ⟨(le_max_left _ _).trans h, ((le_max_left _ _).trans (le_max_right _ _)).trans h⟩

lemma T_eq (k : ℕ) (e1 e2 : ℝ) (he2 : 0 < e2) :
    totalTime k e1 e2 * e2 = 32 * (qConstant k)^2 * (retainedCount k e1 e2 : ℝ) := by
  unfold totalTime; field_simp

lemma R_ge (k : ℕ) (e1 e2 : ℝ) (hC : 1 ≤ copyConstant k) (he1 : 0 ≤ e1) (he12 : e1 < e2) :
    (32 * e2 / (e2 - e1))^2 ≤ (retainedCount k e1 e2 : ℝ) ∧
      testAccuracy e1 e2 = (e2 - e1) / (32 * e2) := by
  refine ⟨?_, rfl⟩
  have hinv : (testAccuracy e1 e2)⁻¹ = 32 * e2 / (e2 - e1) := by
    unfold testAccuracy; rw [inv_div]
  unfold retainedCount
  refine le_trans ?_ (Nat.le_ceil _)
  rw [hinv]
  have : 0 ≤ (32 * e2 / (e2 - e1))^2 := sq_nonneg _
  nlinarith

end LindbladTolerant.Testing.IDL

namespace LindbladTolerant.Testing.IDL
open LindbladTolerant.Testing

lemma est_good {T Γ K a : ℝ} (hT : 0 < T) (hf : |K - Γ * T| ≤ T * a) :
    Γ - a ≤ K / T ∧ K / T ≤ Γ + a := by
  rw [abs_le] at hf
  constructor
  · rw [le_div_iff₀ hT]; nlinarith
  · rw [div_le_iff₀ hT]; nlinarith

lemma Mp_eq {M : ℕ} (hM : (1:ℝ) ≤ M) (Γ T : ℝ) : (M:ℝ) * (Γ * (T / M)) = Γ * T := by
  have : (M:ℝ) ≠ 0 := by linarith
  field_simp

lemma var_le {M : ℕ} (hM : (1:ℝ) ≤ M) (Γ T : ℝ) (hp0 : 0 ≤ Γ * (T / M)) :
    (M:ℝ) * (Γ * (T / M)) * (1 - Γ * (T / M)) ≤ Γ * T := by
  rw [Mp_eq hM]
  have : 0 ≤ Γ * T := by
    have := mul_nonneg (show (0:ℝ) ≤ M by linarith) hp0
    rwa [Mp_eq hM] at this
  nlinarith

lemma p_range {M : ℕ} (hM1 : (1:ℝ) ≤ M) (Γ T bound : ℝ) (hT : 0 < T) (hΓ0 : 0 ≤ Γ)
    (hΓb : Γ ≤ bound) (hM2 : 2 * bound * T ≤ M) : 0 ≤ Γ * (T / M) ∧ Γ * (T / M) ≤ 1 := by
  have hM0 : (0:ℝ) < M := by linarith
  constructor
  · positivity
  · rw [← mul_div_assoc, div_le_iff₀ hM0]
    nlinarith

theorem yes_part {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (bound eps1 eps2 : ℝ) (he1 : 0 ≤ eps1) (he12 : eps1 < eps2)
    (g : Super (Qubits n) (Qubits n)) (hl : LocalGenerator k g) (hdiam : diamond g ≤ bound)
    (hD : frobenius (canonicalD g) ≤ eps1) :
    1 - (1/32 + 1/100) ≤ idealAlgorithmProbability k bound eps1 eps2 g true := by
  have he2 : 0 < eps2 := by linarith
  have hC := (functional_copy_upper_bound k hk).1
  obtain ⟨-, hpar⟩ := upper_parameter_bounds k hk hC
  obtain ⟨hT, -, -⟩ := hpar eps1 eps2 he1 he12
  have hlind : IsLindblad g := by obtain ⟨r, hr, -⟩ := hl; exact ⟨r, hr⟩
  have hΓb : rate g ≤ bound := (strength_bounds hn g hlind).1.trans hdiam
  have hΓ0 := rate_nonneg' hn g hl
  obtain ⟨hq1, hqB⟩ := q_facts k hk
  obtain ⟨hM1, hM2⟩ := M_facts k bound eps1 eps2
  have hTR := T_eq k eps1 eps2 he2
  obtain ⟨hR1, hδdef⟩ := R_ge k eps1 eps2 hC he1 he12
  have hσ := cond_psd hn g hl
  have hΓe1 : rate g ≤ eps1 := by
    by_cases hp : 0 < rate g
    · have h1 := rate_state_identity hn g hlind hp
      have h2 := (jump_state_locality_bounds hn hk g hl hp).2.2.2.1
      have h3 : 1 ≤ Real.sqrt (1 + functional (jumpState g hp)) := by
        have := Real.sq_sqrt (show (0:ℝ) ≤ 1 + functional (jumpState g hp) by linarith)
        nlinarith [Real.sqrt_nonneg (1 + functional (jumpState g hp))]
      nlinarith
    · linarith
  have hδ0 : 0 < testAccuracy eps1 eps2 := by
    rw [hδdef]; apply div_pos <;> linarith
  have hδ1 : testAccuracy eps1 eps2 ≤ 1/16 := by
    rw [hδdef, div_le_iff₀ (by linarith)]; linarith
  obtain ⟨-, hrange, hprob⟩ := (functional_copy_upper_bound k hk).2 n hn _ hδ0 hδ1
  have hq0 : 0 < qConstant k := by linarith
  have ha0 : 0 < (eps2 - eps1) / (16 * qConstant k) := by
    apply div_pos <;> linarith
  have haq : (eps2 - eps1) / (16 * qConstant k) * qConstant k = (eps2 - eps1) / 16 := by
    field_simp
  have hale : (eps2 - eps1) / (16 * qConstant k) ≤ (eps2 - eps1) / 16 := by
    have := mul_le_mul_of_nonneg_left hq1 ha0.le
    linarith
  have hpt : ∀ f : Fin (attemptCount k bound eps1 eps2) → Bool,
      |(successCount f : ℝ) - (attemptCount k bound eps1 eps2 : ℝ) *
          (rate g * (totalTime k eps1 eps2 / attemptCount k bound eps1 eps2))| ≤
        totalTime k eps1 eps2 * ((eps2 - eps1) / (16 * qConstant k)) →
      99/100 ≤ flagDecisionProbability k eps1 eps2 (idealConditional g) f true := by
    intro f hf
    rw [Mp_eq hM1] at hf
    obtain ⟨hlo, hhi⟩ := est_good hT hf
    have hest0 : 0 ≤ (successCount f : ℝ) / totalTime k eps1 eps2 := by positivity
    simp only [flagDecisionProbability]
    by_cases h1 : (successCount f : ℝ) / totalTime k eps1 eps2 ≤ eps2 / (2 * qConstant k)
    · rw [if_pos h1, if_pos trivial]; norm_num
    rw [if_neg h1]
    by_cases h2 : 2 * eps2 ≤ (successCount f : ℝ) / totalTime k eps1 eps2
    · exfalso; linarith
    rw [if_neg h2]
    by_cases h3 : retainedCount k eps1 eps2 ≤ successCount f
    · rw [if_pos h3]
      push Not at h1
      have hp : 0 < rate g := by
        have h1' : eps2 / 2 < (successCount f : ℝ) / totalTime k eps1 eps2 * qConstant k := by
          rwa [div_lt_iff₀ (by linarith), ← mul_assoc, mul_comm _ 2, mul_assoc,
            ← div_lt_iff₀' (by norm_num : (0:ℝ) < 2)] at h1
        have := mul_le_mul_of_nonneg_right hhi hq0.le
        nlinarith
      have hcond : idealConditional g = jumpState g hp := by
        unfold idealConditional; rw [dif_pos hp]
      rw [hcond]
      refine le_trans (hprob g hl hp) (estProb_mono _ (hcond ▸ hσ) k _ _ _ ?_)
      intro x hx
      simp only [decide_eq_true_eq]
      have hs := jump_state_locality_bounds hn hk g hl hp
      have hid := rate_state_identity hn g hlind hp
      obtain ⟨hx0, hx1⟩ := hrange x
      refine yes_arith eps1 eps2 (qConstant k) (rate g) (functional (jumpState g hp))
        (estimatorValue k (testAccuracy eps1 eps2) x) _ _ (testAccuracy eps1 eps2) he12
        hx0 hs.2.2.2.1 (hqB _ hx1) hΓ0 (by rw [← hid]; exact hD) (by linarith) hhi ha0.le
        hδ0.le haq ?_ hx
      rw [hδdef]; field_simp
    · rw [if_neg h3, if_pos trivial]; norm_num
  have hφ0 : ∀ f : Fin (attemptCount k bound eps1 eps2) → Bool,
      0 ≤ flagDecisionProbability k eps1 eps2 (idealConditional g) f true :=
    fun f => fdp_nonneg eps1 eps2 _ hσ f true
  obtain ⟨hp0, hp1⟩ := p_range hM1 (rate g) _ bound hT hΓ0 hΓb hM2
  have hc := cheb _ hp0 hp1 _ (99/100) _ (by positivity) (by norm_num) hφ0 hpt
  have hX := cheb_arith _ (rate g) _ (qConstant k) _ eps2 (eps2 - eps1) (var_le hM1 _ _ hp0)
    (by linarith) hT hq1 he2 (by linarith) hTR hR1
  have := final_arith _ _ hc hX
  unfold idealAlgorithmProbability
  exact this

theorem no_part {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (bound eps1 eps2 : ℝ) (he1 : 0 ≤ eps1) (he12 : eps1 < eps2)
    (g : Super (Qubits n) (Qubits n)) (hl : LocalGenerator k g) (hdiam : diamond g ≤ bound)
    (hD : eps2 ≤ frobenius (canonicalD g)) :
    1 - (1/32 + 1/100) ≤ idealAlgorithmProbability k bound eps1 eps2 g false := by
  have he2 : 0 < eps2 := by linarith
  have hC := (functional_copy_upper_bound k hk).1
  obtain ⟨-, hpar⟩ := upper_parameter_bounds k hk hC
  obtain ⟨hT, -, hR⟩ := hpar eps1 eps2 he1 he12
  have hlind : IsLindblad g := by obtain ⟨r, hr, -⟩ := hl; exact ⟨r, hr⟩
  have hΓb : rate g ≤ bound := (strength_bounds hn g hlind).1.trans hdiam
  have hΓ0 := rate_nonneg' hn g hl
  obtain ⟨hq1, hqB⟩ := q_facts k hk
  obtain ⟨hM1, hM2⟩ := M_facts k bound eps1 eps2
  have hTR := T_eq k eps1 eps2 he2
  obtain ⟨hR1, hδdef⟩ := R_ge k eps1 eps2 hC he1 he12
  have hσ := cond_psd hn g hl
  have hp : 0 < rate g := by
    by_contra hcon
    have h0 : rate g = 0 := le_antisymm (not_lt.mp hcon) hΓ0
    have := D_zero hn g hl h0
    linarith
  have hcond : idealConditional g = jumpState g hp := by
    unfold idealConditional; rw [dif_pos hp]
  have hs := jump_state_locality_bounds hn hk g hl hp
  have hid := rate_state_identity hn g hlind hp
  have hsq := hqB _ (hs.2.2.2.2.trans (le_of_eq (by unfold functionalBound; ring)))
  have hq0 : 0 < qConstant k := by linarith
  have hΓq : eps2 ≤ rate g * qConstant k := by
    have := mul_le_mul_of_nonneg_left hsq hΓ0
    linarith
  have hδ0 : 0 < testAccuracy eps1 eps2 := by
    rw [hδdef]; apply div_pos <;> linarith
  have hδ1 : testAccuracy eps1 eps2 ≤ 1/16 := by
    rw [hδdef, div_le_iff₀ (by linarith)]; linarith
  obtain ⟨-, hrange, hprob⟩ := (functional_copy_upper_bound k hk).2 n hn _ hδ0 hδ1
  have h2q : eps2 / (2 * qConstant k) ≤ eps2 / 2 := by
    apply div_le_div_of_nonneg_left he2.le (by norm_num); linarith
  have hφ0 : ∀ f : Fin (attemptCount k bound eps1 eps2) → Bool,
      0 ≤ flagDecisionProbability k eps1 eps2 (idealConditional g) f false :=
    fun f => fdp_nonneg eps1 eps2 _ hσ f false
  obtain ⟨hp0, hp1⟩ := p_range hM1 (rate g) _ bound hT hΓ0 hΓb hM2
  have hR1' : (1:ℝ) ≤ retainedCount k eps1 eps2 := by
    refine le_trans ?_ hR1
    have : 1 ≤ 32 * eps2 / (eps2 - eps1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  unfold idealAlgorithmProbability
  by_cases hbig : rate g ≤ 4 * eps2
  · have ha0 : 0 < (eps2 - eps1) / (16 * qConstant k) := by
      apply div_pos <;> linarith
    have haq : (eps2 - eps1) / (16 * qConstant k) * qConstant k = (eps2 - eps1) / 16 := by
      field_simp
    have hpt : ∀ f : Fin (attemptCount k bound eps1 eps2) → Bool,
        |(successCount f : ℝ) - (attemptCount k bound eps1 eps2 : ℝ) *
            (rate g * (totalTime k eps1 eps2 / attemptCount k bound eps1 eps2))| ≤
          totalTime k eps1 eps2 * ((eps2 - eps1) / (16 * qConstant k)) →
        99/100 ≤ flagDecisionProbability k eps1 eps2 (idealConditional g) f false := by
      intro f hf
      rw [Mp_eq hM1] at hf
      obtain ⟨hlo, hhi⟩ := est_good hT hf
      have hlo' : eps2 - (eps2 - eps1) / 16 ≤
          (successCount f : ℝ) / totalTime k eps1 eps2 * qConstant k := by
        have := mul_le_mul_of_nonneg_right hlo hq0.le
        nlinarith
      simp only [flagDecisionProbability]
      by_cases h1 : (successCount f : ℝ) / totalTime k eps1 eps2 ≤ eps2 / (2 * qConstant k)
      · exfalso
        rw [le_div_iff₀ (by linarith)] at h1
        nlinarith
      rw [if_neg h1]
      by_cases h2 : 2 * eps2 ≤ (successCount f : ℝ) / totalTime k eps1 eps2
      · rw [if_pos h2, if_neg (by simp)]; norm_num
      rw [if_neg h2]
      have h3 := hR f (lt_of_not_ge h1) (lt_of_not_ge h2)
      rw [if_pos h3, hcond]
      refine le_trans (hprob g hl hp) (estProb_mono _ (hcond ▸ hσ) k _ _ _ ?_)
      intro x hx
      rw [decide_eq_false_iff_not, not_le]
      obtain ⟨hx0, hx1⟩ := hrange x
      have hΓa : 0 ≤ rate g - (eps2 - eps1) / (16 * qConstant k) := by
        have := mul_le_mul_of_nonneg_right hq1 ha0.le
        nlinarith
      refine no_arith eps1 eps2 (qConstant k) (rate g) (functional (jumpState g hp))
        (estimatorValue k (testAccuracy eps1 eps2) x) _ _ (testAccuracy eps1 eps2) he12
        hx0 hs.2.2.2.1 (hqB _ hx1) hΓa (by rw [← hid]; exact hD) hbig hlo ha0.le
        hδ0.le haq ?_ hx
      rw [hδdef]; field_simp
    have hc := cheb _ hp0 hp1 _ (99/100) _ (by positivity) (by norm_num) hφ0 hpt
    have hX := cheb_arith _ (rate g) _ (qConstant k) _ eps2 (eps2 - eps1)
      (var_le hM1 _ _ hp0) hbig hT hq1 he2 (by linarith) hTR hR1
    exact final_arith _ _ hc hX
  · push Not at hbig
    have hpt : ∀ f : Fin (attemptCount k bound eps1 eps2) → Bool,
        |(successCount f : ℝ) - (attemptCount k bound eps1 eps2 : ℝ) *
            (rate g * (totalTime k eps1 eps2 / attemptCount k bound eps1 eps2))| ≤
          totalTime k eps1 eps2 * (rate g / 2) →
        99/100 ≤ flagDecisionProbability k eps1 eps2 (idealConditional g) f false := by
      intro f hf
      rw [Mp_eq hM1] at hf
      obtain ⟨hlo, -⟩ := est_good hT hf
      simp only [flagDecisionProbability]
      have h1 : ¬ (successCount f : ℝ) / totalTime k eps1 eps2 ≤ eps2 / (2 * qConstant k) := by
        intro h; linarith
      have h2 : 2 * eps2 ≤ (successCount f : ℝ) / totalTime k eps1 eps2 := by linarith
      rw [if_neg h1, if_pos h2, if_neg (by simp)]; norm_num
    have hc := cheb _ hp0 hp1 _ (99/100) _ (by positivity) (by norm_num) hφ0 hpt
    have hX := cheb_arith2 _ (rate g) _ (qConstant k) _ eps2
      (var_le hM1 _ _ hp0) hbig hT hq1 he2 hTR hR1'
    exact final_arith _ _ hc hX

end LindbladTolerant.Testing.IDL

open LindbladTolerant.Testing in
theorem solution {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (bound eps1 eps2 : ℝ) (hbound : 0 < bound) (he1 : 0 ≤ eps1)
    (he12 : eps1 < eps2) (he2 : eps2 ≤ bound / Real.sqrt 2)
    (g : Super (Qubits n) (Qubits n)) (hg : SourceClass k bound g) :
    (frobenius (canonicalD g) ≤ eps1 →
      1 - (1/32 + 1/100) ≤ idealAlgorithmProbability k bound eps1 eps2 g true) ∧
    (eps2 ≤ frobenius (canonicalD g) →
      1 - (1/32 + 1/100) ≤ idealAlgorithmProbability k bound eps1 eps2 g false) :=
  ⟨fun hD => LindbladTolerant.Testing.IDL.yes_part hn hk bound eps1 eps2 he1 he12 g hg.1 hg.2 hD,
   fun hD => LindbladTolerant.Testing.IDL.no_part hn hk bound eps1 eps2 he1 he12 g hg.1 hg.2 hD⟩
