-- Prove2me | solution 1 for StabPolytopeMagic.eq_E3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:57:05.15243+00:00
-- url     : https://prove2.me/submissions/2a9ad282-cb51-4073-8717-816c2b5a4cd6

import Definitions.hex_bc.hex_80.Def_StabPolytopeMagic_Typicality

set_option autoImplicit false

open StabPolytopeMagic
open MeasureTheory Filter Topology Matrix

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace E3

/-! ## One-dimensional Gaussian moments -/

/-- `g m = ∫ x^m e^{-x²} dx`. -/
noncomputable def g (m : ℕ) : ℝ := ∫ x : ℝ, x ^ m * Real.exp (-x ^ 2)

theorem g_half (j : ℕ) : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * j) * Real.exp (-x ^ 2) =
    1 / 2 * Real.Gamma ((((2 * j : ℕ) : ℝ) + 1) / 2) := by
  have hq : (-1 : ℝ) < ((2 * j : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((2 * j : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((2 * j : ℕ) : ℝ)) (by norm_num) hq
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  show x ^ (2 * j) * Real.exp (-x ^ 2) = x ^ (((2 * j : ℕ) : ℝ)) * Real.exp (-x ^ (2 : ℝ))
  rw [Real.rpow_natCast, Real.rpow_two]

theorem g_even (j : ℕ) : g (2 * j) = Real.Gamma ((((2 * j : ℕ) : ℝ) + 1) / 2) := by
  unfold g
  have h := integral_comp_abs (f := fun x : ℝ => x ^ (2 * j) * Real.exp (-x ^ 2))
  have e : ∀ x : ℝ, |x| ^ (2 * j) * Real.exp (-|x| ^ 2) = x ^ (2 * j) * Real.exp (-x ^ 2) :=
    fun x => by rw [Even.pow_abs (even_two_mul j), sq_abs]
  simp only [e] at h
  rw [h, g_half]
  ring

theorem g_odd (m : ℕ) (hm : Odd m) : g m = 0 := by
  unfold g
  have h := integral_neg_eq_self (fun x : ℝ => x ^ m * Real.exp (-x ^ 2)) volume
  simp only [hm.neg_pow, neg_sq, neg_mul, integral_neg] at h
  linarith

theorem g0_eq : g 0 = Real.Gamma (1 / 2) := by
  have := g_even 0
  simp only [Nat.mul_zero, Nat.cast_zero, zero_add] at this
  exact this

theorem g0_pos : 0 < g 0 := by
  rw [g0_eq]; exact Real.Gamma_pos_of_pos (by norm_num)

theorem g2_eq : g 2 = g 0 / 2 := by
  have h := g_even 1
  rw [g0_eq]
  simp only [Nat.mul_one] at h
  rw [h]
  rw [show ((((2 : ℕ) : ℝ) + 1) / 2) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  ring

theorem g4_eq : g 4 = 3 * g 0 / 4 := by
  have h := g_even 2
  rw [g0_eq]
  simp only [show 2 * 2 = 4 from rfl] at h
  rw [h]
  rw [show ((((4 : ℕ) : ℝ) + 1) / 2) = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num)]
  ring

theorem g1_eq : g 1 = 0 := g_odd 1 (by decide)

theorem g3_eq : g 3 = 0 := g_odd 3 (by decide)

/-! ## Gaussian integrals of monomials on `EuclideanSpace` -/

section Gauss

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem gauss_prod (m : ι → ℕ) :
    ∫ x : EuclideanSpace ℝ ι, (∏ i, x.ofLp i ^ m i) * Real.exp (-‖x‖ ^ 2) = ∏ i, g (m i) := by
  have e : ∀ x : EuclideanSpace ℝ ι, (∏ i, x.ofLp i ^ m i) * Real.exp (-‖x‖ ^ 2) =
      ∏ i, (x.ofLp i ^ m i * Real.exp (-(x.ofLp i) ^ 2)) := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum,
      ← Finset.prod_mul_distrib]
  simp only [e]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  have h2 := hmp.integral_comp' (fun y : ι → ℝ => ∏ i, (y i ^ m i * Real.exp (-(y i) ^ 2)))
  have h3 : ∀ x : EuclideanSpace ℝ ι, (MeasurableEquiv.toLp 2 (ι → ℝ)).symm x = x.ofLp := fun x => rfl
  simp only [h3] at h2
  rw [h2]
  rw [volume_pi]
  rw [integral_fintype_prod_eq_prod (fun (i : ι) (t : ℝ) => t ^ m i * Real.exp (-t ^ 2))]
  rfl

end Gauss

end E3

set_option autoImplicit false

open StabPolytopeMagic
open MeasureTheory Filter Topology Matrix

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace KLD

open QAlgorithms QAlgorithms.Stabilizer

/-! ## One-qubit Paulis -/

theorem pmat_herm (p : Pauli) : (p.mat)ᴴ = p.mat := by
  cases p <;> (ext a b; cases a <;> cases b <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, Matrix.one_apply])

/-- `i^x` for `x ∈ ZMod 4` -/
noncomputable def ipow (x : ZMod 4) : ℂ := Complex.I ^ x.val

theorem I_pow_mod (m : ℕ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

theorem ipow_add (x y : ZMod 4) : ipow (x + y) = ipow x * ipow y := by
  unfold ipow
  rw [ZMod.val_add, ← pow_add, I_pow_mod (x.val + y.val)]

theorem ipow_zero : ipow 0 = 1 := by simp [ipow]

theorem ipow_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ipow (∑ i ∈ s, f i) = ∏ i ∈ s, ipow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ipow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ipow_add, ih]

theorem ipow_norm (x : ZMod 4) : ‖ipow x‖ = 1 := by
  simp [ipow]

theorem ipow_ne_zero (x : ZMod 4) : ipow x ≠ 0 := by
  intro h; have := ipow_norm x; rw [h, norm_zero] at this; norm_num at this

theorem pmat_mul (p q : Pauli) :
    p.mat * q.mat = ipow (Pauli.mul p q).1 • (Pauli.mul p q).2.mat := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, pow_two, Complex.I_mul_I]; ring
  cases p <;> cases q <;> (ext a b; cases a <;> cases b <;>
    simp [Pauli.mat, Pauli.mul, ipow, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_bool, h1, h3, hI3]) <;> (try norm_num) <;> (try ring_nf) <;>
      (try simp [Complex.I_sq]) <;> (try norm_num)

theorem pmat_trace_mul (p q : Pauli) : trace (p.mat * q.mat) = if p = q then 2 else 0 := by
  cases p <;> cases q <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_bool] <;> (try norm_num)

theorem pmat_swap (a b c d : Bool) :
    ∑ p : Pauli, p.mat a b * p.mat c d = if a = d ∧ b = c then 2 else 0 := by
  have hsum : ∀ f : Pauli → ℂ, ∑ p : Pauli, f p = f .I + f .X + f .Y + f .Z := by
    intro f
    have : (Finset.univ : Finset Pauli) = {Pauli.I, Pauli.X, Pauli.Y, Pauli.Z} := by
      ext p; cases p <;> simp
    rw [this]
    simp [Finset.sum_insert, add_assoc]
  rw [hsum]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.one_apply] <;> (try ring_nf) <;>
    (try simp [Complex.I_sq]) <;> (try norm_num)

/-! ## Pauli strings -/

variable {n : ℕ}

theorem pauli_apply (σ : Fin n → Pauli) (y z : Qubits n) :
    pauli σ y z = ∏ q, (σ q).mat (y q) (z q) := by
  simp [pauli, pauliOps, PauliString.toMatrix]

theorem toMatrix_apply (P : PauliString n) (y z : Qubits n) :
    P.toMatrix y z = ipow P.phase * ∏ q, (P.ops q).mat (y q) (z q) := by
  simp [PauliString.toMatrix, ipow]

theorem toMatrix_eq (P : PauliString n) : P.toMatrix = ipow P.phase • pauli P.ops := by
  ext y z
  rw [toMatrix_apply, Matrix.smul_apply, pauli_apply, smul_eq_mul]

theorem complete (y z u v : Qubits n) :
    ∑ σ : Fin n → Pauli, pauli σ y z * pauli σ u v = if y = v ∧ z = u then (2 : ℂ) ^ n else 0 := by
  simp only [pauli_apply]
  have : ∀ σ : Fin n → Pauli, (∏ q, (σ q).mat (y q) (z q)) * ∏ q, (σ q).mat (u q) (v q) =
      ∏ q, ((σ q).mat (y q) (z q) * (σ q).mat (u q) (v q)) := fun σ => by
    rw [Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun σ _ => this σ]
  rw [← Fintype.prod_sum (fun q (p : Pauli) => p.mat (y q) (z q) * p.mat (u q) (v q))]
  simp only [pmat_swap]
  rw [Finset.prod_ite_zero]
  by_cases h : y = v ∧ z = u
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg, if_neg h]
    intro hh
    apply h
    exact ⟨funext fun q => (hh q (Finset.mem_univ q)).1, funext fun q => (hh q (Finset.mem_univ q)).2⟩

theorem parseval (A B : Mat n) :
    ∑ σ : Fin n → Pauli, trace (pauli σ * A) * trace (pauli σ * B) = (2 : ℂ) ^ n * trace (A * B) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have e1 : ∀ σ : Fin n → Pauli,
      (∑ y, ∑ z, pauli σ y z * A z y) * (∑ u, ∑ v, pauli σ u v * B v u) =
      ∑ y, ∑ z, ∑ u, ∑ v, (pauli σ y z * pauli σ u v) * (A z y * B v u) := by
    intro σ
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [Finset.sum_congr rfl fun σ _ => e1 σ]
  rw [Finset.sum_comm]
  have e2 : ∀ y : Qubits n, ∑ σ : Fin n → Pauli, ∑ z, ∑ u, ∑ v,
      (pauli σ y z * pauli σ u v) * (A z y * B v u) = (2 : ℂ) ^ n * ∑ z, A z y * B y z := by
    intro y
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single y]
      · rw [← Finset.sum_mul, complete]
        simp
      · intro v _ hv
        rw [← Finset.sum_mul, complete, if_neg (by tauto), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro v _
      rw [← Finset.sum_mul, complete, if_neg (by tauto), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun y _ => e2 y, ← Finset.mul_sum, Finset.sum_comm]

theorem toMatrix_mul (P Q : PauliString n) : P.toMatrix * Q.toMatrix = (P.mul Q).toMatrix := by
  ext y w
  rw [Matrix.mul_apply, toMatrix_apply]
  simp only [toMatrix_apply]
  have e : ∀ z : Qubits n, ipow P.phase * (∏ q, (P.ops q).mat (y q) (z q)) *
      (ipow Q.phase * ∏ q, (Q.ops q).mat (z q) (w q)) =
      ipow P.phase * ipow Q.phase * ∏ q, ((P.ops q).mat (y q) (z q) * (Q.ops q).mat (z q) (w q)) := by
    intro z; rw [Finset.prod_mul_distrib]; ring
  rw [Finset.sum_congr rfl fun z _ => e z, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun q (c : Bool) => (P.ops q).mat (y q) c * (Q.ops q).mat c (w q))]
  have e2 : ∀ q, ∑ c : Bool, (P.ops q).mat (y q) c * (Q.ops q).mat c (w q) =
      ipow (Pauli.mul (P.ops q) (Q.ops q)).1 * (Pauli.mul (P.ops q) (Q.ops q)).2.mat (y q) (w q) := by
    intro q
    have := congrArg (fun M => M (y q) (w q)) (pmat_mul (P.ops q) (Q.ops q))
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact this
  simp only [e2]
  rw [Finset.prod_mul_distrib, PauliString.mul, ipow_add, ipow_add, ipow_sum]
  ring

theorem pauli_herm (σ : Fin n → Pauli) : (pauli σ)ᴴ = pauli σ := by
  ext y z
  rw [Matrix.conjTranspose_apply, pauli_apply, pauli_apply, star_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have := congrArg (fun M => M (y q) (z q)) (pmat_herm (σ q))
  simp only [Matrix.conjTranspose_apply] at this
  exact this

theorem star_ipow (x : ZMod 4) : star (ipow x) = ipow (-x) := by
  have h1 : star (ipow x) * ipow x = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ipow_norm]
    norm_num
  have h2 : ipow x * ipow (-x) = 1 := by
    rw [← ipow_add, add_neg_cancel, ipow_zero]
  calc star (ipow x) = star (ipow x) * (ipow x * ipow (-x)) := by rw [h2, mul_one]
    _ = ipow (-x) := by rw [← mul_assoc, h1, one_mul]

theorem toMatrix_conjTranspose (P : PauliString n) :
    (P.toMatrix)ᴴ = (⟨-P.phase, P.ops⟩ : PauliString n).toMatrix := by
  rw [toMatrix_eq, toMatrix_eq, Matrix.conjTranspose_smul, pauli_herm, star_ipow]

theorem toMatrix_one : (⟨0, fun _ => Pauli.I⟩ : PauliString n).toMatrix = 1 := by
  ext y z
  rw [toMatrix_apply, ipow_zero, one_mul]
  simp only [Pauli.mat, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro hh; apply h; funext q; exact hh q (Finset.mem_univ q)

theorem mem_pauliGroup (U : Matrix.unitaryGroup (Qubits n) ℂ) (hU : U ∈ pauliGroup n) :
    ∃ P : PauliString n, (U : Matrix (Qubits n) (Qubits n) ℂ) = P.toMatrix := by
  unfold pauliGroup at hU
  induction hU using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨⟨0, fun _ => Pauli.I⟩, by rw [toMatrix_one]; rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    refine ⟨P.mul Q, ?_⟩
    rw [Submonoid.coe_mul, hP, hQ, toMatrix_mul]
  | inv x _ hx =>
    obtain ⟨P, hP⟩ := hx
    refine ⟨⟨-P.phase, P.ops⟩, ?_⟩
    rw [← toMatrix_conjTranspose, ← hP]
    rfl

/-! ## Pure states -/

theorem sum_normSq (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ‖ψ‖ = 1) :
    ∑ y, star (ψ y) * ψ y = 1 := by
  have h := EuclideanSpace.norm_eq ψ
  rw [hψ] at h
  have h2 : ∑ y, ‖ψ y‖ ^ 2 = 1 := by
    have h3 : Real.sqrt (∑ y, ‖ψ y‖ ^ 2) ^ 2 = 1 := by rw [← h]; norm_num
    rwa [Real.sq_sqrt (by positivity)] at h3
  have e : ∀ y, star (ψ y) * ψ y = ((‖ψ y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e]
  rw [← Complex.ofReal_sum, h2, Complex.ofReal_one]

theorem fix_trace (M : Matrix (Qubits n) (Qubits n) ℂ) (ψ : EuclideanSpace ℂ (Qubits n))
    (hψ : ‖ψ‖ = 1) (hM : act M ψ = ψ) : trace (M * pureDensity ψ) = 1 := by
  have hv : M.mulVec (WithLp.ofLp ψ) = WithLp.ofLp ψ := by
    have := congrArg WithLp.ofLp hM
    simpa [act] using this
  rw [← sum_normSq ψ hψ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity, Matrix.of_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy := congrFun hv y
  simp only [Matrix.mulVec, dotProduct] at hy
  calc ∑ z, M y z * (ψ z * (starRingEnd ℂ) (ψ y))
      = (∑ z, M y z * ψ z) * (starRingEnd ℂ) (ψ y) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => ?_; ring
    _ = star (ψ y) * ψ y := by
        have : (∑ z, M y z * ψ z) = ψ y := hy
        rw [this, mul_comm]; rfl

theorem pd_herm (ψ : EuclideanSpace ℂ (Qubits n)) : (pureDensity ψ)ᴴ = pureDensity ψ := by
  ext a b
  simp [pureDensity, Matrix.conjTranspose_apply, mul_comm]

theorem pd_mul_self (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ‖ψ‖ = 1) :
    pureDensity ψ * pureDensity ψ = pureDensity ψ := by
  ext a b
  simp only [Matrix.mul_apply, pureDensity, Matrix.of_apply]
  have := sum_normSq ψ hψ
  calc ∑ c, ψ a * (starRingEnd ℂ) (ψ c) * (ψ c * (starRingEnd ℂ) (ψ b))
      = ψ a * (∑ c, star (ψ c) * ψ c) * (starRingEnd ℂ) (ψ b) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Complex.star_def]; ring
    _ = ψ a * (starRingEnd ℂ) (ψ b) := by rw [this, mul_one]

theorem t_real (σ : Fin n → Pauli) (ψ : EuclideanSpace ℂ (Qubits n)) :
    star (trace (pauli σ * pureDensity ψ)) = trace (pauli σ * pureDensity ψ) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pd_herm, pauli_herm,
    Matrix.trace_mul_comm]

theorem sum_t_sq (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ‖ψ‖ = 1) :
    ∑ σ : Fin n → Pauli, ‖trace (pauli σ * pureDensity ψ)‖ ^ 2 = (2 : ℝ) ^ n := by
  have h := parseval (pureDensity ψ) (pureDensity ψ)
  have htr : trace (pureDensity ψ) = 1 := by
    have := fix_trace 1 ψ hψ (by simp [act])
    rwa [Matrix.one_mul] at this
  rw [pd_mul_self ψ hψ, htr] at h
  have e : ∀ σ : Fin n → Pauli, ((‖trace (pauli σ * pureDensity ψ)‖ ^ 2 : ℝ) : ℂ) =
      trace (pauli σ * pureDensity ψ) * trace (pauli σ * pureDensity ψ) := by
    intro σ
    have ht := t_real σ ψ
    have e1 : trace (pauli σ * pureDensity ψ) * star (trace (pauli σ * pureDensity ψ)) =
        ((‖trace (pauli σ * pureDensity ψ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← e1, ht]
  have h2 : ((∑ σ : Fin n → Pauli, ‖trace (pauli σ * pureDensity ψ)‖ ^ 2 : ℝ) : ℂ) =
      ((2 : ℝ) ^ n : ℝ) := by
    rw [Complex.ofReal_sum]
    simp only [e]
    rw [h]; push_cast; ring
  exact_mod_cast h2

/-! ## Stabilizer states -/

theorem part1 (ψ : EuclideanSpace ℂ (Qubits n)) (hst : IsStabilizerState ψ) :
    (Finset.univ.filter fun σ : Fin n → Pauli => trace (pauli σ * pureDensity ψ) ≠ 0).card = 2 ^ n ∧
      ∀ σ : Fin n → Pauli, trace (pauli σ * pureDensity ψ) ≠ 0 →
        ‖trace (pauli σ * pureDensity ψ)‖ = 1 := by
  obtain ⟨hψ, S, hS, hcard, hfix⟩ := hst
  have htr1 : ∀ M ∈ S, trace ((M : Matrix (Qubits n) (Qubits n) ℂ) * pureDensity ψ) = 1 :=
    fun M hM => fix_trace _ ψ hψ (hfix M hM)
  have hrep : ∀ M ∈ S, ∃ P : PauliString n, (M : Matrix (Qubits n) (Qubits n) ℂ) = P.toMatrix :=
    fun M hM => mem_pauliGroup M (hS.1 hM)
  have hfin : Finite S := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  haveI : Fintype S := Fintype.ofFinite S
  let P : S → PauliString n := fun M => Classical.choose (hrep M.1 M.2)
  have hP : ∀ M : S, ((M.1 : Matrix.unitaryGroup (Qubits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ) =
      ipow (P M).phase • pauli (P M).ops := fun M => by
    rw [← toMatrix_eq]; exact Classical.choose_spec (hrep M.1 M.2)
  have ht_f : ∀ M : S, ipow (P M).phase * trace (pauli (P M).ops * pureDensity ψ) = 1 := by
    intro M
    have := htr1 M.1 M.2
    rw [hP M, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at this
    exact this
  have hnorm_f : ∀ M : S, ‖trace (pauli (P M).ops * pureDensity ψ)‖ = 1 := by
    intro M
    have := congrArg norm (ht_f M)
    rw [norm_mul, ipow_norm, one_mul, norm_one] at this
    exact this
  let f : S → (Fin n → Pauli) := fun M => (P M).ops
  have hinj : Function.Injective f := by
    intro M M' h
    have e1 := ht_f M
    have e2 := ht_f M'
    have h' : (P M).ops = (P M').ops := h
    rw [h'] at e1
    have ht0 : trace (pauli (P M').ops * pureDensity ψ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e2; exact zero_ne_one e2
    have hab : ipow (P M).phase = ipow (P M').phase := mul_right_cancel₀ ht0 (e1.trans e2.symm)
    apply Subtype.ext
    apply Subtype.ext
    rw [hP M, hP M', h', hab]
  set I := Finset.univ.image f with hIdef
  have hIcard : I.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  have hI1 : ∀ σ ∈ I, ‖trace (pauli σ * pureDensity ψ)‖ = 1 := by
    intro σ hσ
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hσ
    exact hnorm_f M
  have hzero : ∀ σ ∉ I, trace (pauli σ * pureDensity ψ) = 0 := by
    have hsum := sum_t_sq ψ hψ
    rw [← Finset.sum_add_sum_compl I] at hsum
    have hIs : ∑ σ ∈ I, ‖trace (pauli σ * pureDensity ψ)‖ ^ 2 = (2 : ℝ) ^ n := by
      rw [Finset.sum_congr rfl (fun σ hσ => by rw [hI1 σ hσ]), Finset.sum_const, hIcard]
      simp
    have h0 : ∑ σ ∈ Iᶜ, ‖trace (pauli σ * pureDensity ψ)‖ ^ 2 = 0 := by linarith
    intro σ hσ
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => sq_nonneg _)).mp h0 σ
      (Finset.mem_compl.mpr hσ)
    have : ‖trace (pauli σ * pureDensity ψ)‖ = 0 := by
      rcases (sq_eq_zero_iff.mp this) with h; exact h
    exact norm_eq_zero.mp this
  have hfilter : (Finset.univ.filter fun σ : Fin n → Pauli =>
      trace (pauli σ * pureDensity ψ) ≠ 0) = I := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; by_contra hσ; exact h (hzero σ hσ)
    · intro hσ h0
      have := hI1 σ hσ
      rw [h0, norm_zero] at this
      exact zero_ne_one this
  refine ⟨by rw [hfilter, hIcard], fun σ hσ => hI1 σ ?_⟩
  rw [← hfilter]
  simpa using hσ

/-! ## Finiteness of the pure stabilizer projectors -/

theorem stab_values (ψ : EuclideanSpace ℂ (Qubits n)) (hst : IsStabilizerState ψ)
    (σ : Fin n → Pauli) :
    trace (pauli σ * pureDensity ψ) = 0 ∨ trace (pauli σ * pureDensity ψ) = 1 ∨
      trace (pauli σ * pureDensity ψ) = -1 := by
  by_cases h : trace (pauli σ * pureDensity ψ) = 0
  · exact Or.inl h
  right
  have hn1 := (part1 ψ hst).2 σ h
  have hr := t_real σ ψ
  set t := trace (pauli σ * pureDensity ψ) with ht
  have him : t.im = 0 := by
    have := congrArg Complex.im hr
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hre : |t.re| = 1 := by
    have e : t = (t.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [e, Complex.norm_real, Real.norm_eq_abs] at hn1
    exact hn1
  have e : t = (t.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rcases abs_eq (zero_le_one) |>.mp hre with h1 | h1
  · left; rw [e, h1]; simp
  · right; rw [e, h1]; simp

theorem pauli_expand (M : Mat n) :
    ((2 : ℂ) ^ n) • M = ∑ σ : Fin n → Pauli, trace (pauli σ * M) • pauli σ := by
  ext a b
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have e1 : ∀ σ : Fin n → Pauli, (∑ y, ∑ z, pauli σ y z * M z y) * pauli σ a b =
      ∑ y, ∑ z, (pauli σ y z * pauli σ a b) * M z y := by
    intro σ
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [Finset.sum_congr rfl fun σ _ => e1 σ, Finset.sum_comm]
  have e2 : ∀ y : Qubits n, ∑ σ : Fin n → Pauli, ∑ z, (pauli σ y z * pauli σ a b) * M z y =
      ∑ z, (if y = b ∧ z = a then (2 : ℂ) ^ n else 0) * M z y := by
    intro y
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul, complete]
  rw [Finset.sum_congr rfl fun y _ => e2 y]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro z _ hz; rw [if_neg (by tauto), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro z _
    rw [if_neg (by tauto), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The three possible values of a Pauli expectation in a pure stabilizer state. -/
def val3 : Fin 3 → ℂ := ![0, 1, -1]

theorem pureStabStates_finite : (pureStabStates n).Finite := by
  have hsub : pureStabStates n ⊆ Set.range (fun f : (Fin n → Pauli) → Fin 3 =>
      ((2 : ℂ) ^ n)⁻¹ • ∑ σ : Fin n → Pauli, val3 (f σ) • pauli σ) := by
    rintro P ⟨ψ, hst, rfl⟩
    have hv : ∀ σ : Fin n → Pauli, ∃ i : Fin 3, val3 i = trace (pauli σ * pureDensity ψ) := by
      intro σ
      rcases stab_values ψ hst σ with h | h | h
      · exact ⟨0, by rw [h]; rfl⟩
      · exact ⟨1, by rw [h]; rfl⟩
      · exact ⟨2, by rw [h]; rfl⟩
    choose f hf using hv
    refine ⟨f, ?_⟩
    simp only [hf]
    rw [← pauli_expand, smul_smul, inv_mul_cancel₀ (by simp), one_smul]
  exact (Set.finite_range _).subset hsub

end KLD

namespace EA2

open KLD QAlgorithms QAlgorithms.Stabilizer
open scoped ComplexConjugate

variable {n : ℕ}

/-! ## More Pauli algebra -/

theorem sum_sum_prod (f : Fin n → Bool → Bool → ℂ) :
    ∑ y : Qubits n, ∑ z : Qubits n, ∏ q, f q (y q) (z q) =
      ∏ q, ∑ a : Bool, ∑ b : Bool, f q a b := by
  have h1 : ∀ y : Qubits n, ∑ z : Qubits n, ∏ q, f q (y q) (z q) =
      ∏ q, ∑ b : Bool, f q (y q) b := by
    intro y
    rw [Fintype.prod_sum (fun q (b : Bool) => f q (y q) b)]
  simp only [h1]
  rw [Fintype.prod_sum (fun q (a : Bool) => ∑ b : Bool, f q a b)]

theorem trace_pauli_mul (τ σ : Fin n → Pauli) :
    trace (pauli τ * pauli σ) = if τ = σ then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauli_apply]
  have e : ∀ y z : Qubits n, (∏ q, (τ q).mat (y q) (z q)) * (∏ q, (σ q).mat (z q) (y q)) =
      ∏ q, ((τ q).mat (y q) (z q) * (σ q).mat (z q) (y q)) :=
    fun y z => (Finset.prod_mul_distrib).symm
  simp only [e]
  rw [sum_sum_prod (fun q a b => (τ q).mat a b * (σ q).mat b a)]
  have e2 : ∀ q, ∑ a : Bool, ∑ b : Bool, (τ q).mat a b * (σ q).mat b a =
      if τ q = σ q then 2 else 0 := by
    intro q
    rw [← pmat_trace_mul]
    simp [Matrix.trace, Matrix.mul_apply]
  simp only [e2]
  rw [Finset.prod_ite_zero]
  by_cases h : τ = σ
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro hh; apply h; funext q; exact hh q (Finset.mem_univ q)

theorem pauli_one : pauli (fun _ : Fin n => Pauli.I) = 1 := toMatrix_one

theorem trace_pauli (σ : Fin n → Pauli) (hσ : σ ≠ fun _ => Pauli.I) : trace (pauli σ) = 0 := by
  have := trace_pauli_mul σ (fun _ => Pauli.I)
  rw [pauli_one, Matrix.mul_one, if_neg hσ] at this
  exact this

theorem pmul_self (p : Pauli) : Pauli.mul p p = (0, Pauli.I) := by cases p <;> rfl

theorem pauli_mul_self (τ : Fin n → Pauli) : pauli τ * pauli τ = 1 := by
  have h := toMatrix_mul (⟨0, τ⟩ : PauliString n) ⟨0, τ⟩
  have e : (⟨0, τ⟩ : PauliString n).mul ⟨0, τ⟩ = ⟨0, fun _ => Pauli.I⟩ := by
    simp only [PauliString.mul, pmul_self, Finset.sum_const_zero, add_zero]
  rw [e, toMatrix_one] at h
  exact h

theorem card_qubits : (Fintype.card (Qubits n) : ℂ) = (2 : ℂ) ^ n := by simp

theorem trace_one_mat : trace (1 : Mat n) = (2 : ℂ) ^ n := by
  rw [Matrix.trace_one, card_qubits]

/-! ## Pauli coordinates -/

theorem tr_real (σ : Fin n → Pauli) {X : Mat n} (hX : X.IsHermitian) :
    (starRingEnd ℂ) (trace (pauli σ * X)) = trace (pauli σ * X) := by
  have : star (trace (pauli σ * X)) = trace (pauli σ * X) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, pauli_herm,
      Matrix.trace_mul_comm]
  exact this

theorem tr_eq_re (σ : Fin n → Pauli) {X : Mat n} (hX : X.IsHermitian) :
    trace (pauli σ * X) = ((trace (pauli σ * X)).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (tr_real σ hX)).symm

theorem trace_re_real {X : Mat n} (hX : X.IsHermitian) : trace X = ((trace X).re : ℂ) := by
  have := tr_eq_re (fun _ => Pauli.I) hX
  rwa [pauli_one, Matrix.one_mul] at this

theorem sqrt_d_sq : Real.sqrt (2 ^ n) * Real.sqrt (2 ^ n) = (2 : ℝ) ^ n :=
  Real.mul_self_sqrt (by positivity)

theorem sqrt_d_pos : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)

theorem pc_apply (X : Mat n) (σ : PauliIdx n) :
    (pauliCoord n X).ofLp σ = (trace (pauli σ.1 * X)).re / Real.sqrt (2 ^ n) := rfl

theorem pc_inner {X Y : Mat n} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    inner ℝ (pauliCoord n X) (pauliCoord n Y) =
      (trace (X * Y)).re - (trace X).re * (trace Y).re / 2 ^ n := by
  classical
  rw [PiLp.inner_apply]
  simp only [pc_apply, RCLike.inner_apply, conj_trivial]
  have hfull : ∑ σ : Fin n → Pauli, (trace (pauli σ * X)).re * (trace (pauli σ * Y)).re =
      (2 : ℝ) ^ n * (trace (X * Y)).re := by
    have h := parseval X Y
    have e : ∀ σ : Fin n → Pauli, trace (pauli σ * X) * trace (pauli σ * Y) =
        (((trace (pauli σ * X)).re * (trace (pauli σ * Y)).re : ℝ) : ℂ) := by
      intro σ
      rw [tr_eq_re σ hX, tr_eq_re σ hY]
      push_cast
      simp
    simp only [e] at h
    have h2 := congrArg Complex.re h
    rw [Complex.re_sum] at h2
    simp only [Complex.ofReal_re] at h2
    rw [h2, show ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (fun _ => Pauli.I)] at hfull
  rw [pauli_one, Matrix.one_mul, Matrix.one_mul] at hfull
  have hs : ∑ σ : PauliIdx n,
      (trace (pauli σ.1 * Y)).re / Real.sqrt (2 ^ n) * ((trace (pauli σ.1 * X)).re / Real.sqrt (2 ^ n)) =
      (∑ σ : PauliIdx n, (trace (pauli σ.1 * X)).re * (trace (pauli σ.1 * Y)).re) / 2 ^ n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [div_mul_div_comm, sqrt_d_sq]
    ring
  rw [hs]
  have hd : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  linarith

end EA2

namespace EA2

open KLD QAlgorithms QAlgorithms.Stabilizer
open scoped ComplexConjugate

variable {n : ℕ}

/-! ## Inverse Pauli coordinates and linearity -/

/-- The traceless Hermitian matrix with Pauli coordinates `y`. -/
noncomputable def Mof (y : Coord n) : Mat n :=
  ∑ σ : PauliIdx n, (((y.ofLp σ) / Real.sqrt (2 ^ n) : ℝ) : ℂ) • pauli σ.1

theorem Mof_herm (y : Coord n) : (Mof y).IsHermitian := by
  unfold Mof
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.conjTranspose_smul, pauli_herm, Complex.star_def, Complex.conj_ofReal]

theorem Mof_trace (y : Coord n) : trace (Mof y) = 0 := by
  unfold Mof
  rw [Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro σ _
  rw [Matrix.trace_smul, trace_pauli σ.1 σ.2, smul_zero]

theorem div_sd_mul (a : ℝ) : a / Real.sqrt (2 ^ n) * 2 ^ n / Real.sqrt (2 ^ n) = a := by
  have h2 : Real.sqrt (2 ^ n) * Real.sqrt (2 ^ n) = (2 : ℝ) ^ n := sqrt_d_sq
  have hpos : 0 < Real.sqrt ((2 : ℝ) ^ n) := sqrt_d_pos
  set s := Real.sqrt ((2 : ℝ) ^ n)
  rw [← h2]
  field_simp

theorem pc_Mof (y : Coord n) : pauliCoord n (Mof y) = y := by
  ext τ
  rw [pc_apply]
  unfold Mof
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauli_mul, smul_eq_mul]
  rw [Finset.sum_eq_single τ]
  · rw [if_pos rfl]
    rw [show ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact div_sd_mul _
  · intro σ _ hσ
    rw [if_neg (fun h => hσ (Subtype.ext h.symm)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Mof_pc {X : Mat n} (hX : X.IsHermitian) (htr : trace X = 0) :
    Mof (pauliCoord n X) = X := by
  classical
  have h := pauli_expand X
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (fun _ => Pauli.I), pauli_one, Matrix.one_mul, htr,
    zero_smul, zero_add] at h
  unfold Mof
  have e : ∀ σ : PauliIdx n, ((((pauliCoord n X).ofLp σ) / Real.sqrt (2 ^ n) : ℝ) : ℂ) • pauli σ.1 =
      ((2 : ℂ) ^ n)⁻¹ • (trace (pauli σ.1 * X) • pauli σ.1) := by
    intro σ
    rw [pc_apply, smul_smul]
    congr 1
    have h2 : Real.sqrt (2 ^ n) * Real.sqrt (2 ^ n) = (2 : ℝ) ^ n := sqrt_d_sq
    rw [div_div, h2]
    conv_rhs => rw [tr_eq_re σ.1 hX]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun σ _ => e σ, ← Finset.smul_sum, ← h, smul_smul,
    inv_mul_cancel₀ (by simp), one_smul]

theorem pc_zero : pauliCoord n (0 : Mat n) = 0 := by
  ext σ; simp [pc_apply]

theorem pc_add (X Y : Mat n) : pauliCoord n (X + Y) = pauliCoord n X + pauliCoord n Y := by
  ext σ
  simp only [pc_apply, WithLp.ofLp_add, Pi.add_apply, Matrix.mul_add, Matrix.trace_add,
    Complex.add_re, add_div]

theorem pc_sub (X Y : Mat n) : pauliCoord n (X - Y) = pauliCoord n X - pauliCoord n Y := by
  ext σ
  simp only [pc_apply, WithLp.ofLp_sub, Pi.sub_apply, Matrix.mul_sub, Matrix.trace_sub,
    Complex.sub_re, sub_div]

theorem pc_smul (c : ℝ) (X : Mat n) : pauliCoord n ((c : ℂ) • X) = c • pauliCoord n X := by
  ext σ
  simp only [pc_apply, WithLp.ofLp_smul, Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, mul_div_assoc]

theorem pc_rsmul (c : ℝ) (X : Mat n) : pauliCoord n (c • X) = c • pauliCoord n X := by
  ext σ
  simp only [pc_apply, WithLp.ofLp_smul, Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.smul_re, mul_div_assoc]

theorem pc_sum {ι : Type} (s : Finset ι) (X : ι → Mat n) :
    pauliCoord n (∑ i ∈ s, X i) = ∑ i ∈ s, pauliCoord n (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pc_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pc_add, ih]

theorem pc_norm_sq {X : Mat n} (hX : X.IsHermitian) :
    ‖pauliCoord n X‖ ^ 2 = (trace (X * X)).re - (trace X).re ^ 2 / 2 ^ n := by
  rw [← real_inner_self_eq_norm_sq, pc_inner hX hX]; ring

/-! ## The maximally mixed state and `STAB_n` -/

theorem mm_herm : (maxMixed n).IsHermitian := by
  unfold maxMixed
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  congr 1
  simp

theorem mm_trace : trace (maxMixed n) = 1 := by
  unfold maxMixed
  rw [Matrix.trace_smul, trace_one_mat, smul_eq_mul, inv_mul_cancel₀ (by simp)]

theorem pc_mm : pauliCoord n (maxMixed n) = 0 := by
  ext σ
  rw [pc_apply]
  unfold maxMixed
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, trace_pauli σ.1 σ.2]
  simp

theorem pd_trace_one (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ‖ψ‖ = 1) :
    trace (pureDensity ψ) = 1 := by
  have := fix_trace 1 ψ hψ (by simp [act])
  rwa [Matrix.one_mul] at this

theorem STAB_herm_tr {σ : Mat n} (hσ : σ ∈ STAB n) : σ.IsHermitian ∧ trace σ = 1 := by
  have hconv : Convex ℝ {X : Mat n | X.IsHermitian ∧ trace X = 1} := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, hx.1.eq, hy.1.eq]
      simp
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hx.2, hy.2, ← add_smul, hab,
        one_smul]
  have hsub : pureStabStates n ⊆ {X : Mat n | X.IsHermitian ∧ trace X = 1} := by
    rintro P ⟨ψ, hst, rfl⟩
    exact ⟨pd_herm ψ, pd_trace_one ψ hst.1⟩
  exact convexHull_min hsub hconv hσ

theorem Lambda_STAB_nonneg {A σ : Mat n} (hA : A ∈ Lambda n) (hσ : σ ∈ STAB n) :
    0 ≤ (trace (A * σ)).re := by
  have hconv : Convex ℝ {X : Mat n | 0 ≤ (trace (A * X)).re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact convexHull_min (fun P hP => hA.2.2 P hP) hconv hσ

/-! ## (a) The polar body -/

theorem neg_d_cast : (-((2 : ℂ) ^ n)) = (((-(2 : ℝ) ^ n) : ℝ) : ℂ) := by push_cast; ring

theorem key_inner {A σ : Mat n} (hA : A.IsHermitian) (htrA : trace A = 1) (hσ : σ.IsHermitian)
    (htrσ : trace σ = 1) :
    inner ℝ (pauliCoord n (σ - maxMixed n))
        (pauliCoord n ((-((2 : ℂ) ^ n)) • (A - maxMixed n))) =
      1 - 2 ^ n * (trace (A * σ)).re := by
  rw [pc_sub, pc_mm, sub_zero, neg_d_cast, pc_smul, pc_sub, pc_mm, sub_zero,
    real_inner_smul_right, pc_inner hσ hA, htrA, htrσ, Matrix.trace_mul_comm σ A]
  simp only [Complex.one_re, mul_one]
  have hd : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

theorem polar_eq : polar (K n) =
    pauliCoord n '' ((fun A => (-((2 : ℂ) ^ n)) • (A - maxMixed n)) '' Lambda n) := by
  ext Y
  constructor
  · intro hY
    set A : Mat n := maxMixed n - ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) • Mof Y with hAdef
    have hAeq : (-((2 : ℂ) ^ n)) • (A - maxMixed n) = Mof Y := by
      have : A - maxMixed n = -(((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) • Mof Y) := by rw [hAdef]; abel
      rw [this, smul_neg, smul_smul]
      rw [show (-((2 : ℂ) ^ n)) * ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) = -1 by
        push_cast; field_simp]
      rw [neg_one_smul, neg_neg]
    have hAh : A.IsHermitian := by
      rw [hAdef]
      apply mm_herm.sub
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (Mof_herm Y).eq, Complex.star_def,
        Complex.conj_ofReal]
    have hAt : trace A = 1 := by
      rw [hAdef, Matrix.trace_sub, Matrix.trace_smul, Mof_trace, smul_zero, sub_zero, mm_trace]
    refine ⟨(-((2 : ℂ) ^ n)) • (A - maxMixed n), ⟨A, ⟨hAh, hAt, ?_⟩, rfl⟩, ?_⟩
    · intro σ hσ
      have hσS : σ ∈ STAB n := subset_convexHull ℝ _ hσ
      obtain ⟨hσh, hσt⟩ := STAB_herm_tr hσS
      have hx : pauliCoord n (σ - maxMixed n) ∈ K n := ⟨σ - maxMixed n, ⟨σ, hσS, rfl⟩, rfl⟩
      have h1 := hY _ hx
      rw [show Y = pauliCoord n ((-((2 : ℂ) ^ n)) • (A - maxMixed n)) by rw [hAeq, pc_Mof]] at h1
      rw [key_inner hAh hAt hσh hσt] at h1
      have hd : (0 : ℝ) < 2 ^ n := by positivity
      nlinarith
    · rw [hAeq, pc_Mof]
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩ x ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    obtain ⟨hσh, hσt⟩ := STAB_herm_tr hσ
    rw [key_inner hA.1 hA.2.1 hσh hσt]
    have := Lambda_STAB_nonneg hA hσ
    have hd : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith

end EA2

namespace E3

/-! ## Polar decomposition -/

section Polar

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The radial factor `∫_0^∞ r^4 e^{-r²} r^{N-1} dr`. -/
noncomputable def rad (ι : Type) [Fintype ι] : ℝ :=
  ∫ r : Set.Ioi (0 : ℝ), (r : ℝ) ^ 4 * Real.exp (-(r : ℝ) ^ 2)
    ∂(Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1))

theorem polar_int (p : EuclideanSpace ℝ ι → ℝ)
    (hp : ∀ (t : ℝ) (x : EuclideanSpace ℝ ι), 0 < t → p (t • x) = t ^ 4 * p x) :
    ∫ x : EuclideanSpace ℝ ι, p x * Real.exp (-‖x‖ ^ 2) =
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, p θ
        ∂((volume : Measure (EuclideanSpace ℝ ι)).toSphere)) * rad ι := by
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd
    (volume : Measure (EuclideanSpace ℝ ι))
  unfold rad
  rw [← integral_prod_mul (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 => p θ)
    (fun r : Set.Ioi (0 : ℝ) => (r : ℝ) ^ 4 * Real.exp (-(r : ℝ) ^ 2))]
  rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _)]
  have e : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ ι)),
      p ((homeomorphUnitSphereProd _ x).1 : EuclideanSpace ℝ ι) *
        (((homeomorphUnitSphereProd _ x).2 : ℝ) ^ 4 *
          Real.exp (-((homeomorphUnitSphereProd _ x).2 : ℝ) ^ 2)) =
      p x * Real.exp (-‖(x : EuclideanSpace ℝ ι)‖ ^ 2) := by
    intro x
    rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    have hx0 : (x : EuclideanSpace ℝ ι) ≠ 0 := x.2
    have hx : 0 < ‖(x : EuclideanSpace ℝ ι)‖ := norm_pos_iff.mpr hx0
    have h1 := hp ‖(x : EuclideanSpace ℝ ι)‖ (‖(x : EuclideanSpace ℝ ι)‖⁻¹ • (x : EuclideanSpace ℝ ι)) hx
    rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul] at h1
    rw [h1]
    ring
  simp only [e]
  rw [integral_subtype_comap (measurableSet_singleton 0).compl
    (fun x => p x * Real.exp (-‖x‖ ^ 2)), restrict_compl_singleton]

/-- The normalized one-dimensional moments. -/
noncomputable def ee (m : ℕ) : ℝ := g m / g 0

theorem ee0 : ee 0 = 1 := div_self g0_pos.ne'
theorem ee1 : ee 1 = 0 := by rw [ee, g1_eq, zero_div]
theorem ee2 : ee 2 = 1 / 2 := by rw [ee, g2_eq]; field_simp [g0_pos.ne']
theorem ee3 : ee 3 = 0 := by rw [ee, g3_eq, zero_div]
theorem ee4 : ee 4 = 3 / 4 := by rw [ee, g4_eq]; field_simp [g0_pos.ne']

theorem gauss_prod' (m : ι → ℕ) :
    ∫ x : EuclideanSpace ℝ ι, (∏ i, x.ofLp i ^ m i) * Real.exp (-‖x‖ ^ 2) =
      g 0 ^ Fintype.card ι * ∏ i, ee (m i) := by
  rw [gauss_prod]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ee, mul_div_cancel₀ _ g0_pos.ne']

/-- Multiplicity of `l` in `(α, β, γ, δ)`. -/
def mult (α β γ δ l : ι) : ℕ :=
  (if α = l then 1 else 0) + (if β = l then 1 else 0) + (if γ = l then 1 else 0) +
    (if δ = l then 1 else 0)

theorem monomial (x : EuclideanSpace ℝ ι) (α β γ δ : ι) :
    x.ofLp α * x.ofLp β * x.ofLp γ * x.ofLp δ = ∏ l, x.ofLp l ^ mult α β γ δ l := by
  simp only [mult, pow_add, Finset.prod_mul_distrib, Finset.prod_pow_boole, Finset.mem_univ,
    if_true]

theorem isserlis (α β γ δ : ι) :
    ∏ l, ee (mult α β γ δ l) = 1 / 4 * ((if α = β then 1 else 0) * (if γ = δ then 1 else 0) +
      (if α = γ then 1 else 0) * (if β = δ then 1 else 0) +
      (if α = δ then 1 else 0) * (if β = γ then 1 else 0)) := by
  -- the zero cases
  have hz : ∀ l, (mult α β γ δ l = 1 ∨ mult α β γ δ l = 3) → ∏ l, ee (mult α β γ δ l) = 0 := by
    intro l hl
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    rcases hl with h | h <;> rw [h]
    · exact ee1
    · exact ee3
  by_cases hab : α = β
  · subst hab
    by_cases hcd : γ = δ
    · subst hcd
      by_cases hac : α = γ
      · subst hac
        have e : ∀ l, ee (mult α α α α l) = if α = l then ee 4 else 1 := by
          intro l; by_cases h : α = l <;> simp [mult, h, ee0]
        simp only [e, Finset.prod_ite_eq, Finset.mem_univ, if_true, ee4]
        norm_num
      · have e : ∀ l, ee (mult α α γ γ l) = (if α = l then ee 2 else 1) * (if γ = l then ee 2 else 1) := by
          intro l
          by_cases h1 : α = l <;> by_cases h2 : γ = l
          · exact absurd (h1.trans h2.symm) hac
          all_goals simp [mult, h1, h2, ee0]
        simp only [e, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, if_true, ee2,
          if_neg hac]
        norm_num
    · rw [hz δ]
      · simp only [if_true, if_neg hcd]
        by_cases h1 : α = γ <;> by_cases h2 : α = δ
        · exact absurd (h1.symm.trans h2) hcd
        all_goals simp [h1, h2, hcd, Ne.symm hcd]
      · by_cases h1 : α = δ <;> simp [mult, h1, hcd]
  · by_cases hac : α = γ
    · subst hac
      by_cases hbd : β = δ
      · subst hbd
        have e : ∀ l, ee (mult α β α β l) = (if α = l then ee 2 else 1) * (if β = l then ee 2 else 1) := by
          intro l
          by_cases h1 : α = l <;> by_cases h2 : β = l
          · exact absurd (h1.trans h2.symm) hab
          all_goals simp [mult, h1, h2, ee0]
        simp only [e, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, if_true, ee2,
          if_neg hab]
        norm_num
      · rw [hz β]
        · simp [hab, hbd, Ne.symm hab, Ne.symm hbd]
        · simp [mult, hab, hbd, Ne.symm hab, Ne.symm hbd]
    · by_cases had : α = δ
      · subst had
        by_cases hbc : β = γ
        · subst hbc
          have e : ∀ l, ee (mult α β β α l) = (if α = l then ee 2 else 1) * (if β = l then ee 2 else 1) := by
            intro l
            by_cases h1 : α = l <;> by_cases h2 : β = l
            · exact absurd (h1.trans h2.symm) hab
            all_goals simp [mult, h1, h2, ee0]
            all_goals omega
          simp only [e, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, if_true, ee2,
            if_neg hab]
          norm_num
        · rw [hz β]
          · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
          · simp [mult, hab, hbc, hac, Ne.symm hab, Ne.symm hbc, Ne.symm hac]
      · rw [hz α]
        · simp [hab, hac, had, Ne.symm hab, Ne.symm hac, Ne.symm had]
        · simp [mult, hab, hac, had, Ne.symm hab, Ne.symm hac, Ne.symm had]

end Polar

end E3

namespace E3

section Sphere

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem integrable_sphere {f : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ} (hf : Continuous f) :
    Integrable f ((volume : Measure (EuclideanSpace ℝ ι)).toSphere) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem coord_cont (i : ι) :
    Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 => (θ : EuclideanSpace ℝ ι).ofLp i) := by
  fun_prop

/-- The monomial `x_α x_β x_γ x_δ`. -/
noncomputable def mono (α β γ δ : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  x.ofLp α * x.ofLp β * x.ofLp γ * x.ofLp δ

theorem mono_hom (α β γ δ : ι) (t : ℝ) (x : EuclideanSpace ℝ ι) (ht : 0 < t) :
    mono α β γ δ (t • x) = t ^ 4 * mono α β γ δ x := by
  simp only [mono, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem gauss_mono (α β γ δ : ι) :
    ∫ x : EuclideanSpace ℝ ι, mono α β γ δ x * Real.exp (-‖x‖ ^ 2) =
      g 0 ^ Fintype.card ι * ∏ l, ee (mult α β γ δ l) := by
  simp only [mono, monomial]
  exact gauss_prod' _

theorem rad_ne : rad ι ≠ 0 := by
  obtain ⟨α⟩ := (inferInstance : Nonempty ι)
  intro h
  have h1 := polar_int (mono α α α α) (fun t x ht => mono_hom α α α α t x ht)
  rw [h, mul_zero, gauss_mono, isserlis] at h1
  simp only [if_true] at h1
  have : 0 < g 0 ^ Fintype.card ι := pow_pos g0_pos _
  nlinarith

theorem sphere_mono (α β γ δ : ι) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, mono α β γ δ θ
        ∂((volume : Measure (EuclideanSpace ℝ ι)).toSphere) =
      (g 0 ^ Fintype.card ι * ∏ l, ee (mult α β γ δ l)) / rad ι := by
  have h1 := polar_int (mono α β γ δ) (fun t x ht => mono_hom α β γ δ t x ht)
  rw [gauss_mono] at h1
  rw [h1, mul_div_cancel_right₀ _ rad_ne]

theorem sum_isserlis :
    ∑ α : ι, ∑ β : ι, ∏ l, ee (mult α α β β l) =
      ((Fintype.card ι : ℝ) ^ 2 + 2 * Fintype.card ι) / 4 := by
  simp only [isserlis, if_true, one_mul]
  have e : ∀ α β : ι, 1 / 4 * (1 + (if α = β then (1 : ℝ) else 0) * (if α = β then 1 else 0) +
      (if α = β then 1 else 0) * (if α = β then 1 else 0)) =
      1 / 4 + 1 / 2 * (if α = β then 1 else 0) := by
    intro α β; split_ifs <;> norm_num
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, nsmul_eq_mul]
  ring

theorem sphere_total :
    ((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ).toReal =
      g 0 ^ Fintype.card ι * (((Fintype.card ι : ℝ) ^ 2 + 2 * Fintype.card ι) / 4) / rad ι := by
  have h1 : ((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ).toReal =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, ∑ α : ι, ∑ β : ι, mono α α β β θ
        ∂((volume : Measure (EuclideanSpace ℝ ι)).toSphere) := by
    have e : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
        ∑ α : ι, ∑ β : ι, mono α α β β θ = 1 := by
      intro θ
      have hθ : ‖(θ : EuclideanSpace ℝ ι)‖ = 1 := by simp
      have h2 := EuclideanSpace.real_norm_sq_eq (θ : EuclideanSpace ℝ ι)
      rw [hθ] at h2
      simp only [mono]
      have : ∑ α : ι, ∑ β : ι, (θ : EuclideanSpace ℝ ι).ofLp α * (θ : EuclideanSpace ℝ ι).ofLp α *
          (θ : EuclideanSpace ℝ ι).ofLp β * (θ : EuclideanSpace ℝ ι).ofLp β =
          (∑ α : ι, (θ : EuclideanSpace ℝ ι).ofLp α ^ 2) * (∑ β : ι, (θ : EuclideanSpace ℝ ι).ofLp β ^ 2) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        ring
      rw [this, ← h2]; norm_num
    simp only [e, integral_const, smul_eq_mul, mul_one]
    rfl
  rw [h1]
  have hint : ∀ α β : ι, Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 =>
      mono α α β β θ) ((volume : Measure (EuclideanSpace ℝ ι)).toSphere) :=
    fun α β => integrable_sphere (by unfold mono; fun_prop)
  rw [integral_finset_sum _ (fun α _ => integrable_finset_sum _ (fun β _ => hint α β))]
  have e2 : ∀ α : ι, ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, ∑ β : ι, mono α α β β θ
      ∂((volume : Measure (EuclideanSpace ℝ ι)).toSphere) =
      ∑ β : ι, (g 0 ^ Fintype.card ι * ∏ l, ee (mult α α β β l)) / rad ι := by
    intro α
    rw [integral_finset_sum _ (fun β _ => hint α β)]
    simp only [sphere_mono]
  simp only [e2]
  rw [← sum_isserlis]
  simp only [← Finset.sum_div, ← Finset.mul_sum]

/-- Fourth moments of the uniform probability on the unit sphere of `ℝ^N`. -/
theorem usphere_mono (α β γ δ : ι) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, mono α β γ δ θ ∂(uniformSphere (EuclideanSpace ℝ ι)) =
      ((if α = β then 1 else 0) * (if γ = δ then 1 else 0) +
        (if α = γ then 1 else 0) * (if β = δ then 1 else 0) +
        (if α = δ then 1 else 0) * (if β = γ then 1 else 0)) /
        ((Fintype.card ι : ℝ) * (Fintype.card ι + 2)) := by
  unfold uniformSphere
  rw [integral_smul_measure, ENNReal.toReal_inv, sphere_total, sphere_mono, isserlis, smul_eq_mul]
  have h0 : 0 < g 0 ^ Fintype.card ι := pow_pos g0_pos _
  have hr := rad_ne (ι := ι)
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  field_simp

end Sphere

end E3

namespace E3

open scoped ComplexConjugate

section Cplx

variable {R : Type} [Fintype R] [DecidableEq R] {k : ℕ}

/-- `w 0 = 1`, `w 1 = i`. -/
noncomputable def w : Fin 2 → ℂ := ![1, Complex.I]

theorem amp_sum (v : PureSpace R k) (a : R) (j : Fin k) :
    amplitude v a j = ∑ r : Fin 2, w r * ((v.ofLp (a, j, r) : ℝ) : ℂ) := by
  rw [Fin.sum_univ_two]; apply Complex.ext <;> simp [amplitude, w]

theorem conj_amp_sum (v : PureSpace R k) (a : R) (j : Fin k) :
    conj (amplitude v a j) = ∑ r : Fin 2, conj (w r) * ((v.ofLp (a, j, r) : ℝ) : ℂ) := by
  rw [amp_sum, map_sum]; simp only [map_mul, Complex.conj_ofReal]

theorem S1 : ∑ r1 : Fin 2, ∑ r2 : Fin 2, ∑ r3 : Fin 2, ∑ r4 : Fin 2,
    w r1 * conj (w r2) * w r3 * conj (w r4) *
      ((if r1 = r2 then (1 : ℂ) else 0) * (if r3 = r4 then (1 : ℂ) else 0)) = 4 := by
  simp [Fin.sum_univ_two, w] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

theorem S2 : ∑ r1 : Fin 2, ∑ r2 : Fin 2, ∑ r3 : Fin 2, ∑ r4 : Fin 2,
    w r1 * conj (w r2) * w r3 * conj (w r4) *
      ((if r1 = r3 then (1 : ℂ) else 0) * (if r2 = r4 then (1 : ℂ) else 0)) = 0 := by
  simp [Fin.sum_univ_two, w] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq]

theorem S3 : ∑ r1 : Fin 2, ∑ r2 : Fin 2, ∑ r3 : Fin 2, ∑ r4 : Fin 2,
    w r1 * conj (w r2) * w r3 * conj (w r4) *
      ((if r1 = r4 then (1 : ℂ) else 0) * (if r2 = r3 then (1 : ℂ) else 0)) = 4 := by
  simp [Fin.sum_univ_two, w] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

end Cplx

end E3

namespace E3

open scoped ComplexConjugate

section Moments

theorem toSphere_univ_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ ≠ 0 := by
  intro h
  have h1 := sphere_total (ι := ι)
  rw [h, ENNReal.toReal_zero] at h1
  have : g 0 ^ Fintype.card ι * (((Fintype.card ι : ℝ) ^ 2 + 2 * Fintype.card ι) / 4) / rad ι ≠ 0 := by
    apply div_ne_zero _ rad_ne
    apply mul_ne_zero (pow_pos g0_pos _).ne'
    have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    positivity
  exact this h1.symm

theorem integrable_usphere {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {f : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ} (hf : Continuous f) :
    Integrable f (uniformSphere (EuclideanSpace ℝ ι)) := by
  unfold uniformSphere
  exact (integrable_sphere hf).smul_measure (ENNReal.inv_ne_top.mpr toSphere_univ_ne_zero)

theorem integral_sum4 {X : Type} [MeasurableSpace X] {μ : Measure X}
    (F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → X → ℂ)
    (hF : ∀ r1 r2 r3 r4, Integrable (F r1 r2 r3 r4) μ) :
    ∫ x, ∑ r1, ∑ r2, ∑ r3, ∑ r4, F r1 r2 r3 r4 x ∂μ =
      ∑ r1, ∑ r2, ∑ r3, ∑ r4, ∫ x, F r1 r2 r3 r4 x ∂μ := by
  rw [integral_finset_sum _ (fun r1 _ => integrable_finset_sum _ fun r2 _ =>
    integrable_finset_sum _ fun r3 _ => integrable_finset_sum _ fun r4 _ => hF r1 r2 r3 r4)]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  rw [integral_finset_sum _ (fun r2 _ => integrable_finset_sum _ fun r3 _ =>
    integrable_finset_sum _ fun r4 _ => hF r1 r2 r3 r4)]
  refine Finset.sum_congr rfl fun r2 _ => ?_
  rw [integral_finset_sum _ (fun r3 _ => integrable_finset_sum _ fun r4 _ => hF r1 r2 r3 r4)]
  refine Finset.sum_congr rfl fun r3 _ => ?_
  rw [integral_finset_sum _ (fun r4 _ => hF r1 r2 r3 r4)]

variable {R : Type} [Fintype R] [DecidableEq R] {k : ℕ}

theorem delta3 (a b : R) (j j' : Fin k) (r r' : Fin 2) :
    (((if ((a, j, r) : R × Fin k × Fin 2) = (b, j', r') then (1 : ℝ) else 0) : ℝ) : ℂ) =
      (if a = b ∧ j = j' then 1 else 0) * (if r = r' then 1 else 0) := by
  simp only [Prod.mk.injEq]
  by_cases h1 : a = b <;> by_cases h2 : j = j' <;> by_cases h3 : r = r' <;> simp [h1, h2, h3]

theorem cmoment (hk : 1 ≤ k) [Nonempty R] (a b c e : R) (j j' l l' : Fin k) :
    ∫ θ : Metric.sphere (0 : PureSpace R k) 1,
      amplitude θ.1 a j * conj (amplitude θ.1 b j') * amplitude θ.1 c l *
        conj (amplitude θ.1 e l') ∂(uniformSphere (PureSpace R k)) =
      ((if a = b ∧ j = j' then (1 : ℂ) else 0) * (if c = e ∧ l = l' then 1 else 0) +
        (if a = e ∧ j = l' then 1 else 0) * (if b = c ∧ j' = l then 1 else 0)) /
        (((Fintype.card R * k : ℕ) : ℂ) * (((Fintype.card R * k : ℕ) : ℂ) + 1)) := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hexp : ∀ θ : Metric.sphere (0 : PureSpace R k) 1,
      amplitude θ.1 a j * conj (amplitude θ.1 b j') * amplitude θ.1 c l *
        conj (amplitude θ.1 e l') =
      ∑ r1 : Fin 2, ∑ r2 : Fin 2, ∑ r3 : Fin 2, ∑ r4 : Fin 2,
        (w r1 * conj (w r2) * w r3 * conj (w r4)) *
          ((mono (a, j, r1) (b, j', r2) (c, l, r3) (e, l', r4) θ.1 : ℝ) : ℂ) := by
    intro θ
    simp only [amp_sum, Fin.sum_univ_two, mono, map_add, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  simp only [hexp]
  rw [integral_sum4 (fun r1 r2 r3 r4 (θ : Metric.sphere (0 : PureSpace R k) 1) =>
      w r1 * conj (w r2) * w r3 * conj (w r4) *
        ((mono (a, j, r1) (b, j', r2) (c, l, r3) (e, l', r4) θ.1 : ℝ) : ℂ))
    (fun r1 r2 r3 r4 => ((integrable_usphere (ι := R × Fin k × Fin 2)
      (f := fun θ => mono (a, j, r1) (b, j', r2) (c, l, r3) (e, l', r4) θ.1)
      (by unfold mono; fun_prop)).ofReal).const_mul _)]
  simp only [integral_const_mul, integral_complex_ofReal, usphere_mono]
  push_cast
  simp only [delta3]
  have hcard : (Fintype.card (R × Fin k × Fin 2) : ℂ) = 2 * ((Fintype.card R : ℂ) * k) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [hcard]
  set X1 : ℂ := if a = b ∧ j = j' then 1 else 0
  set X2 : ℂ := if c = e ∧ l = l' then 1 else 0
  set X3 : ℂ := if a = c ∧ j = l then 1 else 0
  set X4 : ℂ := if b = e ∧ j' = l' then 1 else 0
  set X5 : ℂ := if a = e ∧ j = l' then 1 else 0
  set X6 : ℂ := if b = c ∧ j' = l then 1 else 0
  set D : ℂ := (Fintype.card R : ℂ) * k with hDdef
  have hterm : ∀ r1 r2 r3 r4 : Fin 2,
      w r1 * conj (w r2) * w r3 * conj (w r4) *
        ((X1 * (if r1 = r2 then 1 else 0) * (X2 * (if r3 = r4 then 1 else 0)) +
          X3 * (if r1 = r3 then 1 else 0) * (X4 * (if r2 = r4 then 1 else 0)) +
          X5 * (if r1 = r4 then 1 else 0) * (X6 * (if r2 = r3 then 1 else 0))) /
          (2 * D * (2 * D + 2))) =
      X1 * X2 / (2 * D * (2 * D + 2)) * (w r1 * conj (w r2) * w r3 * conj (w r4) *
          ((if r1 = r2 then (1 : ℂ) else 0) * (if r3 = r4 then (1 : ℂ) else 0))) +
        X3 * X4 / (2 * D * (2 * D + 2)) * (w r1 * conj (w r2) * w r3 * conj (w r4) *
          ((if r1 = r3 then (1 : ℂ) else 0) * (if r2 = r4 then (1 : ℂ) else 0))) +
        X5 * X6 / (2 * D * (2 * D + 2)) * (w r1 * conj (w r2) * w r3 * conj (w r4) *
          ((if r1 = r4 then (1 : ℂ) else 0) * (if r2 = r3 then (1 : ℂ) else 0))) := by
    intro r1 r2 r3 r4; ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, S1, S2, S3]
  have hD : D + 1 ≠ 0 := by
    have h : ((Fintype.card R : ℝ) * k + 1 : ℝ) ≠ 0 := by positivity
    rw [hDdef]; exact_mod_cast h
  have hD0 : D ≠ 0 := by
    have h1 : 0 < Fintype.card R := Fintype.card_pos
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h : ((Fintype.card R : ℝ) * k : ℝ) ≠ 0 := by positivity
    rw [hDdef]; exact_mod_cast h
  field_simp
  ring

end Moments

end E3

namespace E3

open scoped ComplexConjugate
open QAlgorithms

instance matBorel' {ι : Type} [Fintype ι] : BorelSpace (Matrix ι ι ℂ) :=
  inferInstanceAs (BorelSpace (ι → ι → ℂ))

instance matSC {ι : Type} [Fintype ι] : SecondCountableTopology (Matrix ι ι ℂ) :=
  inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))

theorem amp_cont {R : Type} [Fintype R] {k : ℕ} (a : R) (j : Fin k) :
    Continuous (fun v : Metric.sphere (0 : PureSpace R k) 1 => amplitude v.1 a j) := by
  have : (fun v : Metric.sphere (0 : PureSpace R k) 1 => amplitude v.1 a j) =
      fun v => (((v.1).ofLp (a, j, 0) : ℝ) : ℂ) + (((v.1).ofLp (a, j, 1) : ℝ) : ℂ) * Complex.I := by
    funext v; apply Complex.ext <;> simp [amplitude]
  rw [this]; fun_prop

theorem rs_cont {R : Type} [Fintype R] {k : ℕ} :
    Continuous (fun v : Metric.sphere (0 : PureSpace R k) 1 => reducedState v.1) := by
  apply continuous_matrix
  intro a b
  simp only [reducedState, Matrix.of_apply]
  apply continuous_finset_sum
  intro j _
  exact (amp_cont a j).mul (Complex.continuous_conj.comp (amp_cont b j))

theorem int_induced {R : Type} [Fintype R] [DecidableEq R] {k : ℕ} {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : Matrix R R ℂ → G) (hf : Continuous f) :
    ∫ ρ, f ρ ∂(inducedMeasure R k) =
      ∫ v : Metric.sphere (0 : PureSpace R k) 1, f (reducedState v.1)
        ∂(uniformSphere (PureSpace R k)) := by
  unfold inducedMeasure
  exact integral_map rs_cont.measurable.aemeasurable hf.aestronglyMeasurable

theorem integrable_usphereC {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {f : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℂ} (hf : Continuous f) :
    Integrable f (uniformSphere (EuclideanSpace ℝ ι)) := by
  unfold uniformSphere
  exact (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).smul_measure
    (ENNReal.inv_ne_top.mpr toSphere_univ_ne_zero)

theorem ite_and_mul (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
    (if p ∧ r then (1 : ℂ) else 0) * (if q ∧ r then 1 else 0) =
      (if p then 1 else 0) * (if q then 1 else 0) * (if r then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

variable {n k : ℕ}

theorem rho_moment (hk : 1 ≤ k) (a b c e : Qubits n) :
    ∫ ρ, ρ a b * ρ c e ∂(inducedMeasure (Qubits n) k) =
      ((k : ℂ) * (if a = b ∧ c = e then 1 else 0) + (if a = e ∧ c = b then 1 else 0)) /
        ((2 : ℂ) ^ n * ((2 : ℂ) ^ n * k + 1)) := by
  haveI : Nonempty (Qubits n) := ⟨fun _ => false⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [int_induced (fun ρ : Mat n => ρ a b * ρ c e)
    ((continuous_id.matrix_elem a b).mul (continuous_id.matrix_elem c e))]
  simp only [reducedState, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  have hint : ∀ j l : Fin k, Integrable (fun v : Metric.sphere (0 : PureSpace (Qubits n) k) 1 =>
      amplitude v.1 a j * conj (amplitude v.1 b j) * (amplitude v.1 c l * conj (amplitude v.1 e l)))
      (uniformSphere (PureSpace (Qubits n) k)) := by
    intro j l
    apply integrable_usphereC
    exact ((amp_cont a j).mul (Complex.continuous_conj.comp (amp_cont b j))).mul
      ((amp_cont c l).mul (Complex.continuous_conj.comp (amp_cont e l)))
  rw [integral_finset_sum _ (fun l _ => integrable_finset_sum _ (fun j _ => hint j l))]
  have e1 : ∀ l : Fin k, ∫ v : Metric.sphere (0 : PureSpace (Qubits n) k) 1,
      ∑ j : Fin k, amplitude v.1 a j * conj (amplitude v.1 b j) *
        (amplitude v.1 c l * conj (amplitude v.1 e l)) ∂(uniformSphere (PureSpace (Qubits n) k)) =
      ∑ j : Fin k, ((if a = b then (1 : ℂ) else 0) * (if c = e then 1 else 0) +
        (if a = e then (1 : ℂ) else 0) * (if b = c then 1 else 0) * (if j = l then 1 else 0)) /
        (((Fintype.card (Qubits n) * k : ℕ) : ℂ) * (((Fintype.card (Qubits n) * k : ℕ) : ℂ) + 1)) := by
    intro l
    rw [integral_finset_sum _ (fun j _ => hint j l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := cmoment (R := Qubits n) hk a b c e j j l l
    simp only [← mul_assoc] at this ⊢
    rw [this]
    simp only [and_true, ite_and_mul]
  simp only [e1]
  have hcard : ((Fintype.card (Qubits n) * k : ℕ) : ℂ) = (2 : ℂ) ^ n * k := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; ring
  rw [hcard]
  set X : ℂ := (if a = b then (1 : ℂ) else 0) * (if c = e then 1 else 0) with hX
  set Y : ℂ := (if a = e then (1 : ℂ) else 0) * (if b = c then 1 else 0) with hY
  set M : ℂ := (2 : ℂ) ^ n * k * ((2 : ℂ) ^ n * k + 1) with hM
  have hin : ∀ l : Fin k, ∑ j : Fin k, (X + Y * (if j = l then 1 else 0)) / M = (k * X + Y) / M := by
    intro l
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.mul_sum, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      nsmul_eq_mul, mul_one]
  simp only [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hd : (2 : ℂ) ^ n * k + 1 ≠ 0 := by
    have h : ((2 : ℝ) ^ n * k + 1 : ℝ) ≠ 0 := by positivity
    exact_mod_cast h
  have h2 : (2 : ℂ) ^ n ≠ 0 := by simp
  have hXe : X = if a = b ∧ c = e then 1 else 0 := by
    rw [hX]; by_cases p : a = b <;> by_cases q : c = e <;> simp [p, q]
  have hYe : Y = if a = e ∧ c = b then 1 else 0 := by
    rw [hY]
    by_cases p : a = e
    · by_cases q : c = b
      · subst q; simp [p]
      · have q' : ¬ b = c := fun h => q h.symm
        simp [p, q, q']
    · simp [p]
  rw [← hXe, ← hYe, hM]
  field_simp

end E3

namespace E3

open scoped ComplexConjugate
open QAlgorithms

variable {n k : ℕ}

theorem rs_herm {R : Type} [Fintype R] {k : ℕ} (v : PureSpace R k) :
    (reducedState v).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, reducedState, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_conj]
  ring

theorem rs_trace {R : Type} [Fintype R] {k : ℕ} (v : Metric.sphere (0 : PureSpace R k) 1) :
    trace (reducedState v.1) = 1 := by
  have h1 : ‖(v : PureSpace R k)‖ = 1 := by simp
  have h2 := EuclideanSpace.real_norm_sq_eq (v : PureSpace R k)
  rw [h1, one_pow] at h2
  simp only [Matrix.trace, Matrix.diag, reducedState, Matrix.of_apply]
  have e : ∀ (a : R) (j : Fin k), amplitude v.1 a j * conj (amplitude v.1 a j) =
      ((((v.1).ofLp (a, j, 0)) ^ 2 + ((v.1).ofLp (a, j, 1)) ^ 2 : ℝ) : ℂ) := by
    intro a j; rw [Complex.mul_conj, Complex.normSq_apply]; simp [amplitude]; ring
  simp only [e]
  have h4 : ∑ p : R × Fin k × Fin 2, ((v.1).ofLp p) ^ 2 =
      ∑ a : R, ∑ j : Fin k, (((v.1).ofLp (a, j, 0)) ^ 2 + ((v.1).ofLp (a, j, 1)) ^ 2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
  have h3 : ∑ a : R, ∑ j : Fin k, (((v.1).ofLp (a, j, 0)) ^ 2 + ((v.1).ofLp (a, j, 1)) ^ 2) =
      (1 : ℝ) := h4.symm.trans h2.symm
  exact_mod_cast h3

theorem int_ind_integrable {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {k : ℕ}
    (hk : 1 ≤ k) {f : Matrix R R ℂ → ℂ} (hf : Continuous f) :
    Integrable f (inducedMeasure R k) := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  unfold inducedMeasure
  rw [integrable_map_measure hf.aestronglyMeasurable rs_cont.measurable.aemeasurable]
  exact integrable_usphereC (hf.comp rs_cont)

theorem rho_moment' (hk : 1 ≤ k) (a b c e : Qubits n) :
    ∫ ρ, ρ a b * ρ c e ∂(inducedMeasure (Qubits n) k) =
      ((k : ℂ) * ((if a = b then 1 else 0) * (if c = e then 1 else 0)) +
        (if a = e then 1 else 0) * (if c = b then 1 else 0)) /
        ((2 : ℂ) ^ n * ((2 : ℂ) ^ n * k + 1)) := by
  rw [rho_moment hk]
  congr 2
  · congr 1; by_cases p : a = b <;> by_cases q : c = e <;> simp [p, q]
  · by_cases p : a = e <;> by_cases q : c = b <;> simp [p, q]

theorem tr_im_zero {A ρ : Mat n} (hA : A.IsHermitian) (hρ : ρ.IsHermitian) :
    (trace (A * ρ)).im = 0 := by
  have h : star (trace (A * ρ)) = trace (A * ρ) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hρ.eq, Matrix.trace_mul_comm]
  have := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at this
  linarith

theorem part2 (hk : 1 ≤ k) (A : Mat n) (hA : A.IsHermitian) (htr : A.trace = 0)
    (hAA : (A * A).trace.re = 1) :
    ∫ ρ, ((A * ρ).trace.re) ^ 2 ∂(inducedMeasure (Qubits n) k) =
      1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * k + 1)) := by
  haveI : Nonempty (Qubits n) := ⟨fun _ => false⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hcA : Continuous (fun ρ : Mat n => (A * ρ).trace) :=
    (continuous_const.matrix_mul continuous_id).matrix_trace
  rw [int_induced (fun ρ : Mat n => ((A * ρ).trace.re) ^ 2)
    ((Complex.continuous_re.comp hcA).pow 2)]
  have e : ∀ v : Metric.sphere (0 : PureSpace (Qubits n) k) 1,
      ((A * reducedState v.1).trace.re) ^ 2 =
        RCLike.re ((A * reducedState v.1).trace * (A * reducedState v.1).trace) := by
    intro v
    have him := tr_im_zero hA (rs_herm v.1)
    show _ = Complex.re _
    rw [Complex.mul_re, him]; ring
  simp only [e]
  have hI : Integrable (fun v : Metric.sphere (0 : PureSpace (Qubits n) k) 1 =>
      (A * reducedState v.1).trace * (A * reducedState v.1).trace)
      (uniformSphere (PureSpace (Qubits n) k)) :=
    integrable_usphereC ((hcA.comp rs_cont).mul (hcA.comp rs_cont))
  rw [integral_re hI]
  rw [← int_induced (fun ρ : Mat n => (A * ρ).trace * (A * ρ).trace) (hcA.mul hcA)]
  have hexp : ∀ ρ : Mat n, (A * ρ).trace * (A * ρ).trace =
      ∑ a, ∑ b, ∑ c, ∑ e, (A a b * A c e) * (ρ b a * ρ e c) := by
    intro ρ
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  simp only [hexp]
  have hint : ∀ a b c e : Qubits n, Integrable (fun ρ : Mat n => (A a b * A c e) * (ρ b a * ρ e c))
      (inducedMeasure (Qubits n) k) := fun a b c e =>
    (int_ind_integrable hk ((continuous_id.matrix_elem b a).mul
      (continuous_id.matrix_elem e c))).const_mul _
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ fun b _ =>
    integrable_finset_sum _ fun c _ => integrable_finset_sum _ fun e _ => hint a b c e)]
  have h1 : ∀ a : Qubits n, ∫ ρ, ∑ b, ∑ c, ∑ e, (A a b * A c e) * (ρ b a * ρ e c)
      ∂(inducedMeasure (Qubits n) k) =
      ∑ b, ∑ c, ∑ e, (A a b * A c e) * (((k : ℂ) * ((if b = a then 1 else 0) *
        (if e = c then 1 else 0)) + (if b = c then 1 else 0) * (if e = a then 1 else 0)) /
        ((2 : ℂ) ^ n * ((2 : ℂ) ^ n * k + 1))) := by
    intro a
    rw [integral_finset_sum _ (fun b _ => integrable_finset_sum _ fun c _ =>
      integrable_finset_sum _ fun e _ => hint a b c e)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finset_sum _ (fun c _ => integrable_finset_sum _ fun e _ => hint a b c e)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finset_sum _ (fun e _ => hint a b c e)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_const_mul, rho_moment' hk]
  simp only [h1]
  set M : ℂ := (2 : ℂ) ^ n * ((2 : ℂ) ^ n * k + 1) with hM
  have hsplit : ∀ a b c e : Qubits n, (A a b * A c e) * (((k : ℂ) * ((if b = a then 1 else 0) *
      (if e = c then 1 else 0)) + (if b = c then 1 else 0) * (if e = a then 1 else 0)) / M) =
      (A a b * A c e * ((k : ℂ) * ((if b = a then 1 else 0) * (if e = c then 1 else 0)))) / M +
      (A a b * A c e * ((if b = c then 1 else 0) * (if e = a then 1 else 0))) / M := by
    intro a b c e; ring
  have T1 : ∑ a : Qubits n, ∑ b, ∑ c, ∑ e, A a b * A c e * ((k : ℂ) * ((if b = a then 1 else 0) *
      (if e = c then 1 else 0))) = (k : ℂ) * (trace A * trace A) := by
    have h : ∀ a b : Qubits n, ∑ c, ∑ e, A a b * A c e * ((k : ℂ) * ((if b = a then 1 else 0) *
        (if e = c then 1 else 0))) = (if b = a then 1 else 0) * ((k : ℂ) * A a b * trace A) := by
      intro a b
      have h' : ∀ c : Qubits n, ∑ e, A a b * A c e * ((k : ℂ) * ((if b = a then 1 else 0) *
          (if e = c then 1 else 0))) = (if b = a then 1 else 0) * ((k : ℂ) * A a b * A c c) := by
        intro c
        rw [Finset.sum_eq_single c]
        · simp only [if_true]; ring
        · intro e _ he; simp [he]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [h', ← Finset.mul_sum, Matrix.trace, Matrix.diag]
    simp only [h]
    have h2 : ∀ a : Qubits n, ∑ b, (if b = a then (1 : ℂ) else 0) * ((k : ℂ) * A a b * trace A) =
        (k : ℂ) * A a a * trace A := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [h2]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag]
    ring
  have T2 : ∑ a : Qubits n, ∑ b, ∑ c, ∑ e, A a b * A c e * ((if b = c then 1 else 0) *
      (if e = a then 1 else 0)) = trace (A * A) := by
    have h : ∀ a b : Qubits n, ∑ c, ∑ e, A a b * A c e * ((if b = c then 1 else 0) *
        (if e = a then (1 : ℂ) else 0)) = A a b * A b a := by
      intro a b
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro e _ he; simp [he]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        apply Finset.sum_eq_zero
        intro e _
        simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [h, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hsum : ∑ a : Qubits n, ∑ b, ∑ c, ∑ e, (A a b * A c e) * (((k : ℂ) * ((if b = a then 1 else 0) *
      (if e = c then 1 else 0)) + (if b = c then 1 else 0) * (if e = a then 1 else 0)) / M) =
      ((k : ℂ) * (trace A * trace A) + trace (A * A)) / M := by
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_div, T1, T2]
    ring
  rw [hsum, htr, mul_zero, mul_zero, zero_add, hM]
  rw [show ((2 : ℂ) ^ n * ((2 : ℂ) ^ n * k + 1)) = (((2 : ℝ) ^ n * ((2 : ℝ) ^ n * k + 1) : ℝ) : ℂ) by
    push_cast; ring]
  rw [show RCLike.re (trace (A * A) / (((2 : ℝ) ^ n * ((2 : ℝ) ^ n * k + 1) : ℝ) : ℂ)) =
    (trace (A * A)).re / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * k + 1)) from Complex.div_ofReal_re _ _]
  rw [hAA]

end E3

namespace EA2
theorem pc_continuous' {n : ℕ} : Continuous (pauliCoord n) := by
  unfold pauliCoord; fun_prop
end EA2

namespace E3

open scoped ComplexConjugate
open QAlgorithms

variable {n k : ℕ}

theorem part3 (hk : 1 ≤ k) (E : Submodule ℝ (Coord n)) :
    ∫ ρ, ‖E.starProjection (pauliCoord n (ρ - maxMixed n))‖ ^ 2 ∂(inducedMeasure (Qubits n) k) =
      (Module.finrank ℝ E : ℝ) / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * k + 1)) := by
  haveI : Nonempty (Qubits n) := ⟨fun _ => false⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :=
    ⟨stdOrthonormalBasis ℝ E⟩
  have hproj : ∀ y : Coord n, ‖E.starProjection y‖ ^ 2 =
      ∑ i, (inner ℝ ((b i : E) : Coord n) y) ^ 2 := by
    intro y
    rw [Submodule.starProjection_apply]
    change ‖E.orthogonalProjectionOnto y‖ ^ 2 = _
    rw [← b.sum_sq_inner_right]
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hMtr : ∀ i, trace (EA2.Mof ((b i : E) : Coord n) * maxMixed n) = 0 := by
    intro i
    unfold maxMixed
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, EA2.Mof_trace, smul_zero]
  have hinner : ∀ (i : Fin (Module.finrank ℝ E)) (ρ : Mat n), ρ.IsHermitian → trace ρ = 1 →
      inner ℝ ((b i : E) : Coord n) (pauliCoord n (ρ - maxMixed n)) =
        (trace (EA2.Mof ((b i : E) : Coord n) * ρ)).re := by
    intro i ρ hρ htr
    have h1 : ((b i : E) : Coord n) = pauliCoord n (EA2.Mof ((b i : E) : Coord n)) :=
      (EA2.pc_Mof _).symm
    conv_lhs => rw [h1]
    rw [EA2.pc_inner (EA2.Mof_herm _) (hρ.sub EA2.mm_herm)]
    rw [Matrix.trace_sub, htr, EA2.mm_trace, sub_self, Complex.zero_re, mul_zero, zero_div,
      sub_zero, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hMtr i, Complex.zero_re, sub_zero]
  have hcont : Continuous (fun ρ : Mat n => ‖E.starProjection (pauliCoord n (ρ - maxMixed n))‖ ^ 2) :=
    ((E.starProjection.continuous.comp (EA2.pc_continuous'.comp
      (continuous_id.sub continuous_const))).norm).pow 2
  rw [int_induced _ hcont]
  have e : ∀ v : Metric.sphere (0 : PureSpace (Qubits n) k) 1,
      ‖E.starProjection (pauliCoord n (reducedState v.1 - maxMixed n))‖ ^ 2 =
        ∑ i, ((trace (EA2.Mof ((b i : E) : Coord n) * reducedState v.1)).re) ^ 2 := by
    intro v
    rw [hproj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinner i _ (rs_herm v.1) (rs_trace v)]
  simp only [e]
  have hcA : ∀ i, Continuous (fun ρ : Mat n => trace (EA2.Mof ((b i : E) : Coord n) * ρ)) :=
    fun i => (continuous_const.matrix_mul continuous_id).matrix_trace
  have hci : ∀ i, Continuous (fun ρ : Mat n =>
      ((trace (EA2.Mof ((b i : E) : Coord n) * ρ)).re) ^ 2) := fun i =>
    (Complex.continuous_re.comp (hcA i)).pow 2
  have hint : ∀ i, Integrable (fun v : Metric.sphere (0 : PureSpace (Qubits n) k) 1 =>
      ((trace (EA2.Mof ((b i : E) : Coord n) * reducedState v.1)).re) ^ 2)
      (uniformSphere (PureSpace (Qubits n) k)) := fun i =>
    integrable_usphere ((hci i).comp rs_cont)
  rw [integral_finset_sum _ (fun i _ => hint i)]
  have hterm : ∀ i, ∫ v : Metric.sphere (0 : PureSpace (Qubits n) k) 1,
      ((trace (EA2.Mof ((b i : E) : Coord n) * reducedState v.1)).re) ^ 2
        ∂(uniformSphere (PureSpace (Qubits n) k)) =
      1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * k + 1)) := by
    intro i
    rw [← int_induced (fun ρ : Mat n => ((trace (EA2.Mof ((b i : E) : Coord n) * ρ)).re) ^ 2)
      (hci i)]
    apply part2 hk _ (EA2.Mof_herm _) (EA2.Mof_trace _)
    have h := EA2.pc_norm_sq (EA2.Mof_herm ((b i : E) : Coord n))
    rw [EA2.pc_Mof, EA2.Mof_trace, Complex.zero_re] at h
    have hbn : ‖((b i : E) : Coord n)‖ = 1 := b.orthonormal.1 i
    rw [hbn] at h
    norm_num at h
    linarith
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end E3

/-- Eqs. (E2)-(E3) (proof of Theorem 5), arXiv:2609.03944v3, p. 10. For `ρ ∼ π_{d,k}`, `d = 2^n`:
`E(ρ ⊗ ρ) = (k I_{d²} + S)/(d(dk+1))` with `S` the swap on `ℂ^d ⊗ ℂ^d` (E2); for every traceless
Hermitian `A` with `Tr(A²) = 1`, `E[Tr(Aρ)²] = 1/(d(dk+1))`; and for every real subspace `E` of the
traceless Hermitian space with `dim E = q`, `E‖P_E X‖₂² = q/(d(dk+1))`, `X = ρ − I/d`, `P_E` the
Hilbert–Schmidt orthogonal projection (E3). -/
theorem solution (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (∀ a b : QAlgorithms.Qubits n × QAlgorithms.Qubits n,
      ∫ ρ, Matrix.kroneckerMap (· * ·) ρ ρ a b ∂(inducedMeasure (QAlgorithms.Qubits n) k) =
        ((k : ℂ) * (1 : Matrix (QAlgorithms.Qubits n × QAlgorithms.Qubits n)
            (QAlgorithms.Qubits n × QAlgorithms.Qubits n) ℂ) a b +
          (if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0)) /
        ((2 : ℂ) ^ n * ((2 : ℂ) ^ n * k + 1))) ∧
    (∀ A : Mat n, A.IsHermitian → A.trace = 0 → (A * A).trace.re = 1 →
      ∫ ρ, ((A * ρ).trace.re) ^ 2 ∂(inducedMeasure (QAlgorithms.Qubits n) k) =
        1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * k + 1))) ∧
    ∀ E : Submodule ℝ (Coord n),
      ∫ ρ, ‖E.starProjection (pauliCoord n (ρ - maxMixed n))‖ ^ 2
          ∂(inducedMeasure (QAlgorithms.Qubits n) k) =
        (Module.finrank ℝ E : ℝ) / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * k + 1)) := by
  refine ⟨?_, fun A hA htr hAA => E3.part2 hk A hA htr hAA, fun E => E3.part3 hk E⟩
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [Matrix.kroneckerMap_apply]
  rw [E3.rho_moment hk]
  congr 3
  rw [Matrix.one_apply]
  by_cases p : a1 = b1 <;> by_cases q : a2 = b2 <;> simp [p, q]
