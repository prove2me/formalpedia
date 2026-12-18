-- Prove2me | solution 1 for StabPolytopeMagic.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:12:25.219652+00:00
-- url     : https://prove2.me/submissions/54295a0c-5f5d-4d2e-bf9b-e45663a9c63c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_2c.hex_e0.Thm_StabPolytopeMagic_eq_A12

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

namespace EA2

open KLD QAlgorithms QAlgorithms.Stabilizer
open scoped ComplexConjugate

variable {n : ℕ}

/-! ## (b) Pauli invariance and centring -/

theorem pp_right (τ : Fin n → Pauli) (X : Mat n) : X * pauli τ * pauli τ = X := by
  rw [Matrix.mul_assoc, pauli_mul_self, Matrix.mul_one]

theorem pp_left (τ : Fin n → Pauli) (X : Mat n) : pauli τ * (pauli τ * X) = X := by
  rw [← Matrix.mul_assoc, pauli_mul_self, Matrix.one_mul]

theorem pauli_unitary (τ : Fin n → Pauli) : pauli τ ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauli_herm, pauli_mul_self]

theorem act_mul (A B : Mat n) (ψ : EuclideanSpace ℂ (Qubits n)) :
    act (A * B) ψ = act A (act B ψ) := by
  simp [act, Matrix.mulVec_mulVec]

theorem pd_act (U : Mat n) (ψ : EuclideanSpace ℂ (Qubits n)) :
    pureDensity (act U ψ) = U * pureDensity ψ * Uᴴ := by
  ext a b
  simp only [pureDensity, act, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, PiLp.toLp_apply,
    WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Complex.star_def]
  ring

theorem trace_pd_re' (v : EuclideanSpace ℂ (Qubits n)) : (trace (pureDensity v)).re = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem stab_conj (τ : Fin n → Pauli) {ψ : EuclideanSpace ℂ (Qubits n)} (h : IsStabilizerState ψ) :
    IsStabilizerState (act (pauli τ) ψ) := by
  obtain ⟨hψ, S, hS, hcard, hfix⟩ := h
  let u : Matrix.unitaryGroup (Qubits n) ℂ := ⟨pauli τ, pauli_unitary τ⟩
  have hu : u ∈ pauliGroup n := Subgroup.subset_closure ⟨⟨0, τ⟩, rfl⟩
  have hucoe : ((u : Matrix.unitaryGroup (Qubits n) ℂ) : Mat n) = pauli τ := rfl
  have huinv : ((u⁻¹ : Matrix.unitaryGroup (Qubits n) ℂ) : Mat n) = pauli τ := by
    change star (pauli τ) = pauli τ
    rw [Matrix.star_eq_conjTranspose, pauli_herm]
  have hconj : ∀ M : Matrix.unitaryGroup (Qubits n) ℂ,
      (((MulAut.conj u).toMonoidHom M : Matrix.unitaryGroup (Qubits n) ℂ) : Mat n) =
        pauli τ * (M : Mat n) * pauli τ := by
    intro M
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hucoe, huinv]
  refine ⟨?_, S.map (MulAut.conj u).toMonoidHom, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show ‖act (pauli τ) ψ‖ = 1
    have h1 := trace_pd_re' (act (pauli τ) ψ)
    rw [pd_act, Matrix.trace_mul_comm, ← Matrix.mul_assoc, pauli_herm, pauli_mul_self,
      Matrix.one_mul, trace_pd_re', hψ] at h1
    have h3 : 0 ≤ ‖act (pauli τ) ψ‖ := norm_nonneg _
    rw [← Real.sqrt_sq h3, ← h1]
    norm_num
  · rintro _ ⟨M, hM, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact (pauliGroup n).mul_mem ((pauliGroup n).mul_mem hu (hS.1 hM)) ((pauliGroup n).inv_mem hu)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have hab := hS.2.1 a ha b hb
    calc u * a * u⁻¹ * (u * b * u⁻¹) = u * (a * b) * u⁻¹ := by group
      _ = u * (b * a) * u⁻¹ := by rw [hab]
      _ = u * b * u⁻¹ * (u * a * u⁻¹) := by group
  · rintro _ ⟨M, hM, rfl⟩ hneg
    apply hS.2.2 M hM
    rw [hconj] at hneg
    calc (M : Mat n) = pauli τ * (pauli τ * (M : Mat n) * pauli τ) * pauli τ := by
          simp only [← Matrix.mul_assoc, pauli_mul_self, Matrix.one_mul, pp_right]
      _ = -1 := by rw [hneg]; simp [pauli_mul_self]
  · rw [Subgroup.card_map_of_injective (f := (MulAut.conj u).toMonoidHom) (MulAut.conj u).injective]
    exact hcard
  · rintro _ ⟨M, hM, rfl⟩
    rw [hconj, ← act_mul, pp_right, act_mul, hfix M hM]

theorem STAB_conj (τ : Fin n → Pauli) {σ : Mat n} (hσ : σ ∈ STAB n) :
    pauli τ * σ * pauli τ ∈ STAB n := by
  have hconv : Convex ℝ {X : Mat n | pauli τ * X * pauli τ ∈ STAB n} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul] at hx hy ⊢
    exact convex_convexHull ℝ _ hx hy ha hb hab
  have hsub : pureStabStates n ⊆ {X : Mat n | pauli τ * X * pauli τ ∈ STAB n} := by
    rintro P ⟨ψ, hst, rfl⟩
    show pauli τ * pureDensity ψ * pauli τ ∈ STAB n
    apply subset_convexHull
    refine ⟨act (pauli τ) ψ, stab_conj τ hst, ?_⟩
    rw [pd_act, pauli_herm]
  exact convexHull_min hsub hconv hσ

theorem twirl (X : Mat n) :
    ∑ τ : Fin n → Pauli, pauli τ * X * pauli τ = ((2 : ℂ) ^ n * trace X) • (1 : Mat n) := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have e1 : ∀ τ : Fin n → Pauli, ∑ e, (∑ c, pauli τ a c * X c e) * pauli τ e b =
      ∑ c, ∑ e, (pauli τ a c * pauli τ e b) * X c e := by
    intro τ
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  simp only [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ c : Qubits n, ∑ τ : Fin n → Pauli, ∑ e, (pauli τ a c * pauli τ e b) * X c e =
      if a = b then (2 : ℂ) ^ n * X c c else 0 := by
    intro c
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, complete]
    rw [Finset.sum_eq_single c]
    · by_cases h : a = b
      · simp [h]
      · simp [h]
    · intro e _ he; rw [if_neg (by tauto), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [e2]
  by_cases h : a = b
  · simp only [h, if_true, Matrix.trace, Matrix.diag, Finset.mul_sum, mul_one]
  · simp [h]

theorem conj_herm (τ : Fin n → Pauli) {X : Mat n} (hX : X.IsHermitian) :
    (pauli τ * X * pauli τ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, pauli_herm, hX.eq,
    Matrix.mul_assoc]

theorem trace_conj (τ : Fin n → Pauli) (X : Mat n) : trace (pauli τ * X * pauli τ) = trace X := by
  rw [Matrix.trace_mul_comm, pp_left]

theorem conj_mul_conj (τ : Fin n → Pauli) (X Y : Mat n) :
    (pauli τ * X * pauli τ) * (pauli τ * Y * pauli τ) = pauli τ * (X * Y) * pauli τ := by
  simp only [← Matrix.mul_assoc]
  rw [pp_right]

theorem pc_conj_norm (τ : Fin n → Pauli) {X : Mat n} (hX : X.IsHermitian) :
    ‖pauliCoord n (pauli τ * X * pauli τ)‖ = ‖pauliCoord n X‖ := by
  have h1 := pc_norm_sq (conj_herm τ hX)
  rw [conj_mul_conj, trace_conj, trace_conj] at h1
  rw [← pc_norm_sq hX] at h1
  rw [← Real.sqrt_sq (norm_nonneg (pauliCoord n (pauli τ * X * pauli τ))), h1,
    Real.sqrt_sq (norm_nonneg _)]

theorem conj_mm (τ : Fin n → Pauli) : pauli τ * maxMixed n * pauli τ = maxMixed n := by
  unfold maxMixed
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, pauli_mul_self]

theorem K_convex : Convex ℝ (K n) := by
  rintro _ ⟨_, ⟨σ₁, h₁, rfl⟩, rfl⟩ _ ⟨_, ⟨σ₂, h₂, rfl⟩, rfl⟩ a b ha hb hab
  refine ⟨_, ⟨a • σ₁ + b • σ₂, convex_convexHull ℝ _ h₁ h₂ ha hb hab, rfl⟩, ?_⟩
  simp only [pc_sub, pc_add, pc_rsmul, pc_mm, sub_zero]

theorem centering (z : Coord n) (r : ℝ) (hr : 0 ≤ r) (hball : Metric.closedBall z r ⊆ K n) :
    Metric.closedBall 0 r ⊆ K n := by
  classical
  set Z := Mof z with hZ
  have hZh : Z.IsHermitian := Mof_herm z
  have hZt : trace Z = 0 := Mof_trace z
  have hz : z = pauliCoord n Z := (pc_Mof z).symm
  set zc : (Fin n → Pauli) → Coord n := fun τ => pauliCoord n (pauli τ * Z * pauli τ) with hzc
  have hball' : ∀ τ, Metric.closedBall (zc τ) r ⊆ K n := by
    intro τ w hw
    set W := Mof w with hWdef
    have hWh : W.IsHermitian := Mof_herm w
    have hWt : trace W = 0 := Mof_trace w
    have hw0 : w = pauliCoord n W := (pc_Mof w).symm
    have hw' : pauliCoord n (pauli τ * W * pauli τ) ∈ Metric.closedBall z r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
      have e1 : pauli τ * W * pauli τ - Z = pauli τ * (W - pauli τ * Z * pauli τ) * pauli τ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        congr 1
        simp only [← Matrix.mul_assoc, pauli_mul_self, Matrix.one_mul, pp_right]
      have e2 : pauliCoord n (pauli τ * W * pauli τ) - z =
          pauliCoord n (pauli τ * (W - pauli τ * Z * pauli τ) * pauli τ) := by
        rw [hz, ← pc_sub, e1]
      rw [e2, pc_conj_norm τ (hWh.sub (conj_herm τ hZh)), pc_sub, ← hw0]
      exact hw
    obtain ⟨_, ⟨σ, hσ, rfl⟩, hσw⟩ := hball hw'
    obtain ⟨hσh, hσt⟩ := STAB_herm_tr hσ
    have hinj : σ - maxMixed n = pauli τ * W * pauli τ := by
      rw [← Mof_pc (hσh.sub mm_herm) (by rw [Matrix.trace_sub, hσt, mm_trace, sub_self]), hσw,
        Mof_pc (conj_herm τ hWh) (by rw [trace_conj, hWt])]
    refine ⟨_, ⟨pauli τ * σ * pauli τ, STAB_conj τ hσ, rfl⟩, ?_⟩
    show pauliCoord n (pauli τ * σ * pauli τ - maxMixed n) = w
    rw [hw0]
    conv_lhs => rw [← conj_mm τ, ← Matrix.sub_mul, ← Matrix.mul_sub, hinj]
    simp only [← Matrix.mul_assoc, pauli_mul_self, Matrix.one_mul, pp_right]
  have hsum : ∑ τ, zc τ = 0 := by
    simp only [hzc]
    rw [← pc_sum, twirl, hZt, mul_zero, zero_smul, pc_zero]
  have h4 : Fintype.card Pauli = 4 := rfl
  have hcard : (Fintype.card (Fin n → Pauli) : ℝ) = 4 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, h4]; push_cast; ring
  intro y hy
  have hy_eq : ∑ τ : Fin n → Pauli, ((1 : ℝ) / 4 ^ n) • (zc τ + y) = y := by
    rw [← Finset.smul_sum, Finset.sum_add_distrib, hsum, zero_add, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hcard]
    rw [show (1 : ℝ) / 4 ^ n * 4 ^ n = 1 by field_simp, one_smul]
  rw [← hy_eq]
  apply K_convex.sum_mem
  · intro τ _; positivity
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; field_simp
  · intro τ _
    apply hball' τ
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    rwa [Metric.mem_closedBall, dist_zero_right] at hy

end EA2

namespace EA2

open KLD QAlgorithms QAlgorithms.Stabilizer
open scoped ComplexConjugate

variable {n : ℕ}

/-! ## Product stabilizer states -/

/-- `1/√2`. -/
noncomputable def rr : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

theorem rr_sq : rr * rr = 1 / 2 := by
  unfold rr
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; ring

theorem rr_sq' : rr ^ 2 = 1 / 2 := by rw [sq, rr_sq]

theorem conj_rr : (starRingEnd ℂ) rr = rr := by unfold rr; exact Complex.conj_ofReal _

/-- The sign `(-1)^s`. -/
def sgn (s : Bool) : ℂ := if s then -1 else 1

/-- Eigenvector of the one-qubit Pauli `p ∈ {X, Y, Z}` with eigenvalue `(-1)^s`
(the `Z` eigenvectors are also used for `p = I`). -/
noncomputable def ev : Pauli → Bool → Bool → ℂ
  | .X, s, c => rr * (if c then sgn s else 1)
  | .Y, s, c => rr * (if c then sgn s * Complex.I else 1)
  | _, s, c => if c = s then 1 else 0

/-- The axis used for the eigenbasis of a one-qubit Pauli (`Z` for `I`). -/
def axisOf (p : Pauli) : Pauli := if p = .I then .Z else p

theorem axisOf_ne (p : Pauli) : axisOf p ≠ .I := by cases p <;> simp [axisOf]

theorem ev_eigen (p : Pauli) (hp : p ≠ .I) (s y : Bool) :
    ∑ c : Bool, p.mat y c * ev p s c = sgn s * ev p s y := by
  cases p
  · exact absurd rfl hp
  all_goals cases s <;> cases y <;>
    simp [ev, sgn, Pauli.mat, pauliX, pauliY, pauliZ, Fintype.sum_bool, Matrix.diagonal] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring_nf

theorem ev_compl (p : Pauli) (y z : Bool) :
    ∑ s : Bool, ev p s y * (starRingEnd ℂ) (ev p s z) = if y = z then 1 else 0 := by
  cases p <;> cases y <;> cases z <;>
    simp [ev, sgn, Fintype.sum_bool, conj_rr] <;> ring_nf <;>
    simp [rr_sq', Complex.I_sq] <;> ring_nf

theorem ev_spec (p : Pauli) (hp : p ≠ .I) (y z : Bool) :
    ∑ s : Bool, sgn s * ev p s y * (starRingEnd ℂ) (ev p s z) = p.mat y z := by
  cases p
  · exact absurd rfl hp
  all_goals cases y <;> cases z <;>
    simp [ev, sgn, Fintype.sum_bool, conj_rr, Pauli.mat, pauliX, pauliY, pauliZ,
      Matrix.diagonal] <;> ring_nf <;> simp [rr_sq', Complex.I_sq] <;> ring_nf

theorem ev_norm (p : Pauli) (s : Bool) :
    ∑ c : Bool, ev p s c * (starRingEnd ℂ) (ev p s c) = 1 := by
  cases p <;> cases s <;>
    simp [ev, sgn, Fintype.sum_bool, conj_rr] <;> ring_nf <;>
    simp [rr_sq', Complex.I_sq] <;> ring_nf

/-- The product state `⊗_q |a_q, b_q⟩`. -/
noncomputable def pst (a : Fin n → Pauli) (b : Fin n → Bool) : EuclideanSpace ℂ (Qubits n) :=
  WithLp.toLp 2 fun y => ∏ q, ev (a q) (b q) (y q)

theorem pd_pst (a : Fin n → Pauli) (b : Fin n → Bool) (y z : Qubits n) :
    pureDensity (pst a b) y z =
      ∏ q, (ev (a q) (b q) (y q) * (starRingEnd ℂ) (ev (a q) (b q) (z q))) := by
  simp [pureDensity, pst, map_prod, Finset.prod_mul_distrib]

theorem sum_pd_pst (a : Fin n → Pauli) :
    ∑ b : Fin n → Bool, pureDensity (pst a b) = 1 := by
  ext y z
  rw [Matrix.sum_apply]
  simp only [pd_pst]
  rw [← Fintype.prod_sum (fun q (s : Bool) =>
    ev (a q) s (y q) * (starRingEnd ℂ) (ev (a q) s (z q)))]
  simp only [ev_compl]
  rw [Finset.prod_ite_zero, Matrix.one_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro hh; apply h; funext q; exact hh q (Finset.mem_univ q)

/-- The real sign of a product basis vector in the eigenbasis of `P_τ`. -/
def chiR (τ : Fin n → Pauli) (b : Fin n → Bool) : ℝ :=
  ∏ q, (if τ q = .I then 1 else if b q then -1 else 1)

theorem abs_chiR (τ : Fin n → Pauli) (b : Fin n → Bool) : |chiR τ b| = 1 := by
  unfold chiR
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro q _
  split_ifs <;> simp

/-- The complex version of `chiR`. -/
noncomputable def chiC (τ : Fin n → Pauli) (b : Fin n → Bool) : ℂ :=
  ∏ q, (if τ q = .I then 1 else sgn (b q))

theorem chiR_cast (τ : Fin n → Pauli) (b : Fin n → Bool) : ((chiR τ b : ℝ) : ℂ) = chiC τ b := by
  unfold chiR chiC
  push_cast
  refine Finset.prod_congr rfl fun q _ => ?_
  split_ifs <;> simp_all [sgn]

theorem sum_chi_pd_pst (τ : Fin n → Pauli) :
    ∑ b : Fin n → Bool, ((chiR τ b : ℝ) : ℂ) • pureDensity (pst (fun q => axisOf (τ q)) b) =
      pauli τ := by
  ext y z
  rw [Matrix.sum_apply, pauli_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, pd_pst, chiR_cast, chiC]
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun q (s : Bool) => (if τ q = .I then (1 : ℂ) else sgn s) *
    (ev (axisOf (τ q)) s (y q) * (starRingEnd ℂ) (ev (axisOf (τ q)) s (z q))))]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases hq : τ q = .I
  · simp only [hq, if_true, one_mul]
    rw [ev_compl]
    simp [Pauli.mat, Matrix.one_apply]
  · simp only [hq, if_false]
    have hax : axisOf (τ q) = τ q := by simp [axisOf, hq]
    rw [hax]
    have := ev_spec (τ q) hq (y q) (z q)
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring

theorem trace_pd_pst (a : Fin n → Pauli) (b : Fin n → Bool) :
    trace (pureDensity (pst a b)) = 1 := by
  simp only [Matrix.trace, Matrix.diag, pd_pst]
  rw [← Fintype.prod_sum (fun q (c : Bool) => ev (a q) (b q) c * (starRingEnd ℂ) (ev (a q) (b q) c))]
  simp only [ev_norm, Finset.prod_const_one]

theorem norm_pst (a : Fin n → Pauli) (b : Fin n → Bool) : ‖pst a b‖ = 1 := by
  have h := trace_pd_re' (pst a b)
  rw [trace_pd_pst, Complex.one_re] at h
  rw [← Real.sqrt_sq (norm_nonneg _), ← h, Real.sqrt_one]

end EA2

namespace EA2

open KLD QAlgorithms QAlgorithms.Stabilizer
open scoped ComplexConjugate

variable {n : ℕ}

/-! ## The stabilizer group of a product state -/

theorem pmul_I_right (p : Pauli) : Pauli.mul p .I = (0, p) := by cases p <;> rfl

theorem pmul_I_left (p : Pauli) : Pauli.mul .I p = (0, p) := by cases p <;> rfl

/-- Phase exponent `2 b_q` of the `q`-th generator. -/
def beta (b : Fin n → Bool) (q : Fin n) : ZMod 4 := if b q then 2 else 0

theorem beta_add_self (b : Fin n → Bool) (q : Fin n) : beta b q + beta b q = 0 := by
  unfold beta; split_ifs <;> decide

/-- The group element `∏_{q ∈ T} (-1)^{b_q} a_q`. -/
def gen (a : Fin n → Pauli) (b : Fin n → Bool) (T : Finset (Fin n)) : PauliString n :=
  ⟨∑ q ∈ T, beta b q, fun q => if q ∈ T then a q else .I⟩

theorem sum_ind (b : Fin n → Bool) (S : Finset (Fin n)) :
    ∑ q ∈ S, beta b q = ∑ q, if q ∈ S then beta b q else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem gen_mul (a : Fin n → Pauli) (b : Fin n → Bool) (T T' : Finset (Fin n)) :
    (gen a b T).mul (gen a b T') = gen a b (symmDiff T T') := by
  classical
  have hops : ∀ q, Pauli.mul (if q ∈ T then a q else .I) (if q ∈ T' then a q else .I) =
      (0, if q ∈ symmDiff T T' then a q else .I) := by
    intro q
    by_cases h1 : q ∈ T <;> by_cases h2 : q ∈ T' <;>
      simp [h1, h2, Finset.mem_symmDiff, pmul_self, pmul_I_right, pmul_I_left]
  simp only [gen, PauliString.mul, hops, Finset.sum_const_zero, add_zero]
  congr 1
  rw [sum_ind b T, sum_ind b T', sum_ind b (symmDiff T T'), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h1 : q ∈ T <;> by_cases h2 : q ∈ T' <;>
    simp [h1, h2, Finset.mem_symmDiff, beta_add_self]

theorem toMatrix_unitary (P : PauliString n) : P.toMatrix ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, toMatrix_conjTranspose,
    toMatrix_mul]
  have e : P.mul ⟨-P.phase, P.ops⟩ = ⟨0, fun _ => Pauli.I⟩ := by
    simp only [PauliString.mul, pmul_self, Finset.sum_const_zero, add_zero, add_neg_cancel]
  rw [e, toMatrix_one]

/-- The group element as a unitary. -/
noncomputable def gu (a : Fin n → Pauli) (b : Fin n → Bool) (T : Finset (Fin n)) :
    Matrix.unitaryGroup (Qubits n) ℂ :=
  ⟨(gen a b T).toMatrix, toMatrix_unitary _⟩

theorem gu_mul (a : Fin n → Pauli) (b : Fin n → Bool) (T T' : Finset (Fin n)) :
    gu a b T * gu a b T' = gu a b (symmDiff T T') := by
  apply Subtype.ext
  show (gen a b T).toMatrix * (gen a b T').toMatrix = (gen a b (symmDiff T T')).toMatrix
  rw [toMatrix_mul, gen_mul]

theorem gen_empty (a : Fin n → Pauli) (b : Fin n → Bool) :
    gen a b ∅ = ⟨0, fun _ => Pauli.I⟩ := by
  simp [gen]

theorem gu_empty (a : Fin n → Pauli) (b : Fin n → Bool) : gu a b ∅ = 1 := by
  apply Subtype.ext
  show (gen a b ∅).toMatrix = 1
  rw [gen_empty, toMatrix_one]

theorem gu_inv (a : Fin n → Pauli) (b : Fin n → Bool) (T : Finset (Fin n)) :
    (gu a b T)⁻¹ = gu a b T := by
  rw [inv_eq_iff_mul_eq_one, gu_mul, symmDiff_self, Finset.bot_eq_empty, gu_empty]

/-- The stabilizer group of the product state `pst a b`. -/
noncomputable def stabGrp (a : Fin n → Pauli) (b : Fin n → Bool) :
    Subgroup (Matrix.unitaryGroup (Qubits n) ℂ) where
  carrier := Set.range (gu a b)
  mul_mem' := by
    rintro _ _ ⟨T, rfl⟩ ⟨T', rfl⟩
    exact ⟨symmDiff T T', (gu_mul a b T T').symm⟩
  one_mem' := ⟨∅, gu_empty a b⟩
  inv_mem' := by
    rintro _ ⟨T, rfl⟩
    exact ⟨T, (gu_inv a b T).symm⟩

theorem trace_gen_mul (a : Fin n → Pauli) (b : Fin n → Bool) (σ : Fin n → Pauli)
    (T : Finset (Fin n)) :
    trace (pauli σ * (gen a b T).toMatrix) =
      ipow (gen a b T).phase * (if σ = (gen a b T).ops then (2 : ℂ) ^ n else 0) := by
  rw [toMatrix_eq, Matrix.mul_smul, Matrix.trace_smul, trace_pauli_mul, smul_eq_mul]

theorem gu_injective (a : Fin n → Pauli) (b : Fin n → Bool) (ha : ∀ q, a q ≠ .I) :
    Function.Injective (gu a b) := by
  intro T T' h
  have hm : (gen a b T).toMatrix = (gen a b T').toMatrix := congrArg Subtype.val h
  have h1 := trace_gen_mul a b (gen a b T).ops T
  rw [hm, trace_gen_mul, if_pos rfl] at h1
  have hops : (gen a b T).ops = (gen a b T').ops := by
    by_contra hne
    rw [if_neg hne, mul_zero] at h1
    exact mul_ne_zero (ipow_ne_zero _) (by simp) h1.symm
  ext q
  have hq := congrFun hops q
  simp only [gen] at hq
  by_cases h1 : q ∈ T <;> by_cases h2 : q ∈ T'
  · simp [h1, h2]
  · rw [if_pos h1, if_neg h2] at hq; exact absurd hq (ha q)
  · rw [if_neg h1, if_pos h2] at hq; exact absurd hq.symm (ha q)
  · simp [h1, h2]

theorem card_stabGrp (a : Fin n → Pauli) (b : Fin n → Bool) (ha : ∀ q, a q ≠ .I) :
    Nat.card (stabGrp a b) = 2 ^ n := by
  change Nat.card (Set.range (gu a b)) = 2 ^ n
  rw [Nat.card_range_of_injective (gu_injective a b ha), Nat.card_eq_fintype_card,
    Fintype.card_finset, Fintype.card_fin]

theorem gen_ops_ne (a : Fin n → Pauli) (b : Fin n → Bool) (ha : ∀ q, a q ≠ .I)
    {T : Finset (Fin n)} (hT : T ≠ ∅) : (gen a b T).ops ≠ fun _ => Pauli.I := by
  obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hT
  intro h
  have := congrFun h q
  simp only [gen, if_pos hq] at this
  exact ha q this

theorem stabGrp_isStab (a : Fin n → Pauli) (b : Fin n → Bool) (ha : ∀ q, a q ≠ .I) :
    IsStabilizerGroup (stabGrp a b) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨T, rfl⟩
    exact Subgroup.subset_closure ⟨gen a b T, rfl⟩
  · rintro _ ⟨T, rfl⟩ _ ⟨T', rfl⟩
    rw [gu_mul, gu_mul, symmDiff_comm]
  · rintro _ ⟨T, rfl⟩ h
    have h' : (gen a b T).toMatrix = -1 := h
    have htr := congrArg trace h'
    rw [Matrix.trace_neg, trace_one_mat, toMatrix_eq, Matrix.trace_smul, smul_eq_mul] at htr
    by_cases hT : T = ∅
    · subst hT
      rw [gen_empty, pauli_one, trace_one_mat, ipow_zero, one_mul] at htr
      have : (2 : ℂ) ^ n ≠ 0 := by simp
      exact this (by linear_combination htr / 2)
    · rw [trace_pauli _ (gen_ops_ne a b ha hT), mul_zero] at htr
      have : (2 : ℂ) ^ n ≠ 0 := by simp
      exact this (by linear_combination htr)

theorem ipow_beta (b : Fin n → Bool) (q : Fin n) : ipow (beta b q) * sgn (b q) = 1 := by
  unfold beta sgn ipow
  split_ifs
  · have : (2 : ZMod 4).val = 2 := rfl
    rw [this, Complex.I_sq]; ring
  · simp

theorem gen_fix (a : Fin n → Pauli) (b : Fin n → Bool) (ha : ∀ q, a q ≠ .I) (T : Finset (Fin n)) :
    act (gen a b T).toMatrix (pst a b) = pst a b := by
  classical
  ext y
  simp only [act, pst, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, toMatrix_apply]
  have e1 : ∀ z : Qubits n, ipow (gen a b T).phase * (∏ q, ((gen a b T).ops q).mat (y q) (z q)) *
      ∏ q, ev (a q) (b q) (z q) =
      ipow (gen a b T).phase * ∏ q, (((gen a b T).ops q).mat (y q) (z q) * ev (a q) (b q) (z q)) := by
    intro z; rw [mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun z _ => e1 z, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun q (c : Bool) => ((gen a b T).ops q).mat (y q) c * ev (a q) (b q) c)]
  have e2 : ∀ q, ∑ c : Bool, ((gen a b T).ops q).mat (y q) c * ev (a q) (b q) c =
      (if q ∈ T then sgn (b q) else 1) * ev (a q) (b q) (y q) := by
    intro q
    by_cases hq : q ∈ T
    · simp only [gen, if_pos hq]
      exact ev_eigen (a q) (ha q) (b q) (y q)
    · simp only [gen, if_neg hq]
      cases hy : y q <;> simp [Pauli.mat, Matrix.one_apply, Fintype.sum_bool]
  simp only [e2]
  rw [Finset.prod_mul_distrib, ← mul_assoc]
  have e3 : ipow (gen a b T).phase * ∏ q, (if q ∈ T then sgn (b q) else 1) = 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
    simp only [gen]
    rw [ipow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun q _ => ipow_beta b q
  rw [e3, one_mul]

theorem pst_isStab (a : Fin n → Pauli) (b : Fin n → Bool) (ha : ∀ q, a q ≠ .I) :
    IsStabilizerState (pst a b) := by
  refine ⟨norm_pst a b, stabGrp a b, stabGrp_isStab a b ha, card_stabGrp a b ha, ?_⟩
  rintro _ ⟨T, rfl⟩
  exact gen_fix a b ha T

theorem pd_pst_mem (a : Fin n → Pauli) (b : Fin n → Bool) (ha : ∀ q, a q ≠ .I) :
    pureDensity (pst a b) ∈ pureStabStates n :=
  ⟨pst a b, pst_isStab a b ha, rfl⟩

end EA2

namespace EA2

open KLD QAlgorithms QAlgorithms.Stabilizer
open scoped ComplexConjugate

variable {n : ℕ}

/-! ## Bounds on `Λ_n` -/

theorem card_bits : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; ring

theorem mm_mem_STAB : maxMixed n ∈ STAB n := by
  have hZ : ∀ q : Fin n, (fun _ : Fin n => Pauli.Z) q ≠ Pauli.I := fun q => by simp
  have h := sum_pd_pst (n := n) (fun _ => Pauli.Z)
  have e : maxMixed n = ∑ b : Fin n → Bool,
      (((2 : ℝ) ^ n)⁻¹ : ℝ) • pureDensity (pst (fun _ => Pauli.Z) b) := by
    rw [← Finset.smul_sum, h]
    unfold maxMixed
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast
    rfl
  rw [e]
  apply (convex_convexHull ℝ _).sum_mem
  · intro b _; positivity
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_bits]
    field_simp
  · intro b _; exact subset_convexHull ℝ _ (pd_pst_mem _ b hZ)

theorem tr_le_one {A : Mat n} (hA : A ∈ Lambda n) (τ : Fin n → Pauli) :
    |(trace (A * pauli τ)).re| ≤ 1 := by
  set a : Fin n → Pauli := fun q => axisOf (τ q) with hadef
  have ha : ∀ q, a q ≠ .I := fun q => axisOf_ne _
  have hpos : ∀ b, 0 ≤ (trace (A * pureDensity (pst a b))).re :=
    fun b => hA.2.2 _ (pd_pst_mem a b ha)
  have h1 : ∑ b : Fin n → Bool, (trace (A * pureDensity (pst a b))).re = 1 := by
    have := congrArg (fun M => (trace (A * M)).re) (sum_pd_pst a)
    simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_one, hA.2.1,
      Complex.one_re] at this
    exact this
  have h2 : ∑ b : Fin n → Bool, chiR τ b * (trace (A * pureDensity (pst a b))).re =
      (trace (A * pauli τ)).re := by
    have := congrArg (fun M => (trace (A * M)).re) (sum_chi_pd_pst τ)
    simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at this
    exact this
  have hchi : ∀ b, chiR τ b = 1 ∨ chiR τ b = -1 := fun b => by
    have := abs_chiR τ b
    rcases abs_eq (zero_le_one) |>.mp this with h | h
    · exact Or.inl h
    · exact Or.inr h
  rw [abs_le]
  constructor
  · have : 0 ≤ ∑ b : Fin n → Bool, (1 + chiR τ b) * (trace (A * pureDensity (pst a b))).re := by
      apply Finset.sum_nonneg; intro b _
      apply mul_nonneg _ (hpos b)
      rcases hchi b with h | h <;> rw [h] <;> norm_num
    simp only [add_mul, one_mul, Finset.sum_add_distrib, h1, h2] at this
    linarith
  · have : 0 ≤ ∑ b : Fin n → Bool, (1 - chiR τ b) * (trace (A * pureDensity (pst a b))).re := by
      apply Finset.sum_nonneg; intro b _
      apply mul_nonneg _ (hpos b)
      rcases hchi b with h | h <;> rw [h] <;> norm_num
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, h1, h2] at this
    linarith

theorem card_paulis : (Fintype.card (Fin n → Pauli) : ℝ) = 4 ^ n := by
  have h4 : Fintype.card Pauli = 4 := rfl
  rw [Fintype.card_fun, Fintype.card_fin, h4]; push_cast; ring

theorem trAA_le {A : Mat n} (hA : A ∈ Lambda n) : (trace (A * A)).re ≤ 2 ^ n := by
  have hp := parseval A A
  have e : ∀ σ : Fin n → Pauli, trace (pauli σ * A) * trace (pauli σ * A) =
      (((trace (pauli σ * A)).re ^ 2 : ℝ) : ℂ) := by
    intro σ; rw [tr_eq_re σ hA.1]; push_cast; simp; ring
  simp only [e] at hp
  have h2 := congrArg Complex.re hp
  rw [Complex.re_sum] at h2
  simp only [Complex.ofReal_re] at h2
  rw [show ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul] at h2
  have hle : ∑ σ : Fin n → Pauli, (trace (pauli σ * A)).re ^ 2 ≤ ∑ σ : Fin n → Pauli, (1 : ℝ) := by
    apply Finset.sum_le_sum; intro σ _
    have := tr_le_one hA σ
    rw [Matrix.trace_mul_comm] at this
    exact (sq_le_one_iff_abs_le_one _).mpr this
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_paulis] at hle
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hd : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith

theorem Qset_bdd : BddAbove {q : ℝ | ∃ A ∈ Lambda n, q = (trace (A * A)).re} :=
  ⟨2 ^ n, by rintro q ⟨A, hA, rfl⟩; exact trAA_le hA⟩

theorem witness (hn : 1 ≤ n) : ∃ A ∈ Lambda n, (2 : ℝ) / 2 ^ n ≤ (trace (A * A)).re := by
  set τ₀ : Fin n → Pauli := fun _ => Pauli.Z with hτ₀
  have hτ : τ₀ ≠ fun _ => Pauli.I := by
    intro h
    have := congrFun h ⟨0, hn⟩
    simp [hτ₀] at this
  set c : ℂ := ((2 : ℂ) ^ n)⁻¹ with hc
  have hcstar : star c = c := by rw [hc]; simp
  set A : Mat n := c • (1 + pauli τ₀) with hAdef
  have hd : (2 : ℂ) ^ n ≠ 0 := by simp
  refine ⟨A, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.IsHermitian, hAdef, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, pauli_herm, hcstar]
  · rw [hAdef, Matrix.trace_smul, Matrix.trace_add, trace_one_mat, trace_pauli τ₀ hτ, add_zero,
      smul_eq_mul, hc, inv_mul_cancel₀ hd]
  · intro σ hσ
    obtain ⟨ψ, hst, rfl⟩ := hσ
    rw [hAdef, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_add, pd_trace_one ψ hst.1, smul_eq_mul]
    rw [show c = (((2 : ℝ) ^ n)⁻¹ : ℝ) by rw [hc]; push_cast; ring, Complex.re_ofReal_mul]
    apply mul_nonneg (by positivity)
    rcases stab_values ψ hst τ₀ with h | h | h <;> rw [h] <;> norm_num
  · rw [hAdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, pauli_mul_self,
      Matrix.trace_smul]
    simp only [Matrix.trace_add, trace_one_mat, trace_pauli τ₀ hτ, add_zero, zero_add, smul_eq_mul]
    rw [show c * c * ((2 : ℂ) ^ n + (2 : ℂ) ^ n) = (((2 : ℝ) / 2 ^ n : ℝ) : ℂ) by
      rw [hc]; push_cast; field_simp; ring]
    rw [Complex.ofReal_re]

/-! ## Norms of polar points -/

theorem polar_norm {A : Mat n} (hA : A.IsHermitian) (htr : trace A = 1) :
    ‖pauliCoord n ((-((2 : ℂ) ^ n)) • (A - maxMixed n))‖ =
      Real.sqrt (2 ^ n * (2 ^ n * (trace (A * A)).re - 1)) := by
  rw [neg_d_cast, pc_smul, pc_sub, pc_mm, sub_zero, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  have h := pc_norm_sq hA
  rw [htr, Complex.one_re] at h
  have e : (2 : ℝ) ^ n * (2 ^ n * (trace (A * A)).re - 1) =
      ((2 : ℝ) ^ n) ^ 2 * ((trace (A * A)).re - 1 ^ 2 / 2 ^ n) := by
    field_simp
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), ← h,
    Real.sqrt_sq (norm_nonneg _)]

end EA2

namespace EA2

open KLD QAlgorithms QAlgorithms.Stabilizer

variable {n : ℕ}

/-! ## (c) The inradius -/

theorem pc_continuous : Continuous (pauliCoord n) := by
  unfold pauliCoord; fun_prop

theorem K_eq_image : K n = (fun ρ => pauliCoord n (ρ - maxMixed n)) '' STAB n := by
  rw [K, Set.image_image]

theorem K_closed : IsClosed (K n) := by
  rw [K_eq_image]
  exact ((Set.Finite.isCompact_convexHull ℝ (pureStabStates_finite (n := n))).image
    (pc_continuous.comp (continuous_id.sub continuous_const))).isClosed

theorem zero_mem_K : (0 : Coord n) ∈ K n :=
  ⟨maxMixed n - maxMixed n, ⟨maxMixed n, mm_mem_STAB, rfl⟩, by rw [sub_self, pc_zero]⟩

/-- `q ↦ √(d (d q − 1))`. -/
noncomputable def fQ (n : ℕ) (q : ℝ) : ℝ := Real.sqrt (2 ^ n * (2 ^ n * q - 1))

theorem fQ_mono : Monotone (fQ n) := by
  intro x y hxy
  unfold fQ
  apply Real.sqrt_le_sqrt
  gcongr

theorem fQ_cont : Continuous (fQ n) := by unfold fQ; fun_prop

theorem norms_eq : (fun X : Coord n => ‖X‖) '' polar (K n) =
    fQ n '' {q : ℝ | ∃ A ∈ Lambda n, q = (trace (A * A)).re} := by
  rw [polar_eq]
  ext t
  constructor
  · rintro ⟨_, ⟨_, ⟨A, hA, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(trace (A * A)).re, ⟨A, hA, rfl⟩, (polar_norm hA.1 hA.2.1).symm⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨A, hA, rfl⟩, rfl⟩, polar_norm hA.1 hA.2.1⟩

theorem sSup_norms (hn : 1 ≤ n) :
    sSup ((fun X : Coord n => ‖X‖) '' polar (K n)) = fQ n (Q n) := by
  rw [norms_eq]
  obtain ⟨A, hA, _⟩ := witness hn
  exact (Monotone.map_csSup_of_continuousAt (f := fQ n) fQ_cont.continuousAt fQ_mono
    (⟨(trace (A * A)).re, A, hA, rfl⟩ :
      Set.Nonempty {q : ℝ | ∃ A ∈ Lambda n, q = (trace (A * A)).re}) Qset_bdd).symm

theorem R_pos (hn : 1 ≤ n) : 0 < fQ n (Q n) := by
  obtain ⟨A, hA, hAq⟩ := witness hn
  have hQ : (2 : ℝ) / 2 ^ n ≤ Q n := le_trans hAq (le_csSup Qset_bdd ⟨A, hA, rfl⟩)
  unfold fQ
  apply Real.sqrt_pos.mpr
  have hd : (0 : ℝ) < 2 ^ n := by positivity
  have h2 : (2 : ℝ) ^ n * (2 / 2 ^ n) = 2 := by field_simp
  have h3 : (2 : ℝ) ^ n * Q n ≥ 2 := by
    have := mul_le_mul_of_nonneg_left hQ hd.le
    linarith
  nlinarith

theorem inradius_eq (hn : 1 ≤ n) :
    inradius (K n) = 1 / sSup ((fun X : Coord n => ‖X‖) '' polar (K n)) := by
  set N := (fun X : Coord n => ‖X‖) '' polar (K n) with hN
  set R := sSup N with hR
  have hRpos : 0 < R := by rw [hR, hN, sSup_norms hn]; exact R_pos hn
  have hNbdd : BddAbove N := by
    rw [hN, norms_eq]
    exact ⟨fQ n (2 ^ n), by rintro _ ⟨q, ⟨A, hA, rfl⟩, rfl⟩; exact fQ_mono (trAA_le hA)⟩
  have hNne : N.Nonempty := ⟨‖(0 : Coord n)‖, 0, fun x _ => by simp, rfl⟩
  have hYR : ∀ Y ∈ polar (K n), ‖Y‖ ≤ R := fun Y hY => le_csSup hNbdd ⟨Y, hY, rfl⟩
  have hub : ∀ r ∈ {r : ℝ | 0 ≤ r ∧ ∃ z : Coord n, Metric.closedBall z r ⊆ K n}, r ≤ 1 / R := by
    rintro r ⟨hr0, z, hz⟩
    have h0 := centering z r hr0 hz
    rcases eq_or_lt_of_le hr0 with hr | hrpos
    · rw [← hr]; positivity
    have hRr : R ≤ 1 / r := by
      apply csSup_le hNne
      rintro _ ⟨Y, hY, rfl⟩
      by_cases hY0 : Y = 0
      · subst hY0; simp only [norm_zero]; positivity
      have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
      have hx : (r / ‖Y‖) • Y ∈ K n := by
        apply h0
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity), div_mul_cancel₀ _ hYpos.ne']
      have h1 := hY _ hx
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
      rw [le_div_iff₀ hrpos]
      have : r / ‖Y‖ * ‖Y‖ ^ 2 = ‖Y‖ * r := by field_simp
      linarith
    rw [le_div_iff₀ hRpos]
    calc r * R ≤ r * (1 / r) := mul_le_mul_of_nonneg_left hRr hr0
      _ = 1 := by field_simp
  have hball : Metric.closedBall (0 : Coord n) (1 / R) ⊆ K n := by
    intro y hy
    by_contra hyK
    obtain ⟨f, u, hfK, hfy⟩ := geometric_hahn_banach_closed_point K_convex K_closed hyK
    set w := (InnerProductSpace.toDual ℝ (Coord n)).symm f with hwdef
    have hw : ∀ x, inner ℝ w x = f x := fun x => InnerProductSpace.toDual_symm_apply
    have hu : 0 < u := by
      have := hfK 0 zero_mem_K
      rwa [map_zero] at this
    have hY : (1 / u) • w ∈ polar (K n) := by
      intro x hx
      rw [real_inner_smul_right, real_inner_comm, hw]
      have := hfK x hx
      rw [one_div, inv_mul_le_iff₀ hu]; linarith
    have hYR' := hYR _ hY
    have h1 : inner ℝ y ((1 / u) • w) ≤ 1 := by
      calc inner ℝ y ((1 / u) • w) ≤ ‖y‖ * ‖(1 / u) • w‖ := real_inner_le_norm _ _
        _ ≤ (1 / R) * R := by
          apply mul_le_mul _ hYR' (norm_nonneg _) (by positivity)
          rwa [Metric.mem_closedBall, dist_zero_right] at hy
        _ = 1 := by field_simp
    have h2 : 1 < inner ℝ y ((1 / u) • w) := by
      rw [real_inner_smul_right, real_inner_comm, hw]
      rw [one_div, lt_inv_mul_iff₀ hu]; linarith
    linarith
  unfold inradius
  apply le_antisymm
  · apply csSup_le (show Set.Nonempty {r : ℝ | 0 ≤ r ∧ ∃ z : Coord n, Metric.closedBall z r ⊆ K n}
      from ⟨0, le_refl 0, 0, fun x hx => by
        rw [Metric.closedBall_zero, Set.mem_singleton_iff] at hx; rw [hx]; exact zero_mem_K⟩)
    exact hub
  · exact le_csSup ⟨1 / R, hub⟩ ⟨by positivity, 0, hball⟩

theorem ball_sub (hn : 1 ≤ n) :
    Metric.closedBall (0 : Coord n) (1 / sSup ((fun X : Coord n => ‖X‖) '' polar (K n))) ⊆ K n := by
  set N := (fun X : Coord n => ‖X‖) '' polar (K n) with hN
  set R := sSup N with hR
  have hRpos : 0 < R := by rw [hR, hN, sSup_norms hn]; exact R_pos hn
  have hNbdd : BddAbove N := by
    rw [hN, norms_eq]
    exact ⟨fQ n (2 ^ n), by rintro _ ⟨q, ⟨A, hA, rfl⟩, rfl⟩; exact fQ_mono (trAA_le hA)⟩
  have hYR : ∀ Y ∈ polar (K n), ‖Y‖ ≤ R := fun Y hY => le_csSup hNbdd ⟨Y, hY, rfl⟩
  intro y hy
  by_contra hyK
  obtain ⟨f, u, hfK, hfy⟩ := geometric_hahn_banach_closed_point K_convex K_closed hyK
  set w := (InnerProductSpace.toDual ℝ (Coord n)).symm f with hwdef
  have hw : ∀ x, inner ℝ w x = f x := fun x => InnerProductSpace.toDual_symm_apply
  have hu : 0 < u := by
    have := hfK 0 zero_mem_K
    rwa [map_zero] at this
  have hY : (1 / u) • w ∈ polar (K n) := by
    intro x hx
    rw [real_inner_smul_right, real_inner_comm, hw]
    have := hfK x hx
    rw [one_div, inv_mul_le_iff₀ hu]; linarith
  have hYR' := hYR _ hY
  have h1 : inner ℝ y ((1 / u) • w) ≤ 1 := by
    calc inner ℝ y ((1 / u) • w) ≤ ‖y‖ * ‖(1 / u) • w‖ := real_inner_le_norm _ _
      _ ≤ (1 / R) * R := by
        apply mul_le_mul _ hYR' (norm_nonneg _) (by positivity)
        rwa [Metric.mem_closedBall, dist_zero_right] at hy
      _ = 1 := by field_simp
  have h2 : 1 < inner ℝ y ((1 / u) • w) := by
    rw [real_inner_smul_right, real_inner_comm, hw]
    rw [one_div, lt_inv_mul_iff₀ hu]; linarith
  linarith

end EA2


namespace WIT

open KLD EA2 QAlgorithms QAlgorithms.Stabilizer
open scoped ComplexConjugate ComplexOrder

variable {n : ℕ}

/-! ## A witness with `Tr(A²) = 2` -/

/-- Product of one-qubit labels (phase dropped). -/
def pm (p q : Pauli) : Pauli := (Pauli.mul p q).2

theorem pm_inv (p q : Pauli) : pm p (pm p q) = q := by cases p <;> cases q <;> rfl

theorem pm_comm (p q : Pauli) : pm p q = pm q p := by cases p <;> cases q <;> rfl

theorem ph_IZ (p q : Pauli) (hp : p = .I ∨ p = .Z) (hq : q = .I ∨ q = .Z) :
    (Pauli.mul p q).1 = 0 ∧ (pm p q = .I ∨ pm p q = .Z) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide

theorem ipow1_ne_ipow3 : ipow 1 ≠ ipow 3 := by
  unfold ipow
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rw [h1, h3]
  intro h
  have e : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, pow_two, Complex.I_mul_I]; ring
  rw [pow_one, e] at h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem phase_comm (p q : Pauli) (h : ipow (Pauli.mul p q).1 = ipow (Pauli.mul q p).1) :
    (Pauli.mul p q).1 = 0 := by
  cases p <;> cases q <;> simp only [Pauli.mul] at h ⊢ <;>
    first | rfl | exact absurd h ipow1_ne_ipow3 | exact absurd h (Ne.symm ipow1_ne_ipow3)

/-- The labels allowed in the witness: anything on `q0`, `I` or `Z` elsewhere. -/
def Gs (q0 : Fin n) : Finset (Fin n → Pauli) :=
  Fintype.piFinset (fun q => if q = q0 then Finset.univ else {Pauli.I, Pauli.Z})

theorem mem_Gs (q0 : Fin n) (σ : Fin n → Pauli) :
    σ ∈ Gs q0 ↔ ∀ q, q ≠ q0 → σ q = .I ∨ σ q = .Z := by
  simp only [Gs, Fintype.mem_piFinset]
  constructor
  · intro h q hq
    have := h q
    rw [if_neg hq] at this
    simpa using this
  · intro h q
    by_cases hq : q = q0
    · rw [if_pos hq]; exact Finset.mem_univ _
    · rw [if_neg hq]; simpa using h q hq

theorem card_Gs (q0 : Fin n) : (Gs q0).card = 2 * 2 ^ n := by
  rw [Gs, Fintype.card_piFinset]
  have e : ∀ q, ((if q = q0 then (Finset.univ : Finset Pauli) else {Pauli.I, Pauli.Z}).card) =
      2 * (if q = q0 then 2 else 1) := by
    intro q; split_ifs <;> decide
  simp only [e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite_eq', Finset.mem_univ, if_true]
  ring

theorem one_mem_Gs (q0 : Fin n) : (fun _ => Pauli.I) ∈ Gs q0 := by
  rw [mem_Gs]; intro q _; exact Or.inl rfl

/-- The witness `A = d⁻¹ Σ_{σ ∈ G} P_σ = ½(I + X + Y + Z) ⊗ |0…0⟩⟨0…0|`. -/
noncomputable def Aw (q0 : Fin n) : Mat n := ((2 : ℂ) ^ n)⁻¹ • ∑ σ ∈ Gs q0, pauli σ

theorem trace_pauli_Aw (q0 : Fin n) (τ : Fin n → Pauli) :
    trace (pauli τ * Aw q0) = if τ ∈ Gs q0 then 1 else 0 := by
  unfold Aw
  rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
  simp only [trace_pauli_mul, Finset.sum_ite_eq, smul_eq_mul]
  split_ifs <;> simp

theorem Aw_herm (q0 : Fin n) : (Aw q0).IsHermitian := by
  unfold Aw
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun σ _ => pauli_herm σ

theorem Aw_trace (q0 : Fin n) : trace (Aw q0) = 1 := by
  have := trace_pauli_Aw q0 (fun _ => Pauli.I)
  rw [pauli_one, Matrix.one_mul, if_pos (one_mem_Gs q0)] at this
  exact this

theorem Aw_sq (q0 : Fin n) : (trace (Aw q0 * Aw q0)).re = 2 := by
  have h : trace (Aw q0 * Aw q0) = 2 := by
    conv_lhs => rw [show Aw q0 * Aw q0 = ((2 : ℂ) ^ n)⁻¹ • ∑ σ ∈ Gs q0, pauli σ * Aw q0 by
      unfold Aw; rw [Matrix.smul_mul, Finset.sum_mul]]
    rw [Matrix.trace_smul, Matrix.trace_sum]
    simp only [trace_pauli_Aw]
    rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, card_Gs, smul_eq_mul,
      nsmul_eq_mul]
    push_cast
    field_simp
  rw [h]; simp

/-! ## The character argument -/

theorem eigen (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ‖ψ‖ = 1) (σ : Fin n → Pauli)
    (ht : trace (pauli σ * pureDensity ψ) = 1 ∨ trace (pauli σ * pureDensity ψ) = -1) :
    pauli σ * pureDensity ψ = trace (pauli σ * pureDensity ψ) • pureDensity ψ := by
  set t := trace (pauli σ * pureDensity ψ) with htdef
  set ρ := pureDensity ψ with hρdef
  have hρ2 : ρ * ρ = ρ := pd_mul_self ψ hψ
  have hρh : ρᴴ = ρ := pd_herm ψ
  have htr : trace ρ = 1 := EA2.pd_trace_one ψ hψ
  have hst : star t = t := by rcases ht with h | h <;> rw [h] <;> simp
  have htt : t * t = 1 := by rcases ht with h | h <;> rw [h] <;> norm_num
  have hPP : pauli σ * pauli σ = 1 := pauli_mul_self σ
  have htr2 : trace (ρ * pauli σ) = t := by rw [Matrix.trace_mul_comm]
  set D := pauli σ * ρ - t • ρ with hD
  have hDh : Dᴴ = ρ * pauli σ - t • ρ := by
    rw [hD, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hρh,
      pauli_herm, hst]
  have hρ2' : ∀ X : Mat n, ρ * (ρ * X) = ρ * X := by
    intro X; rw [← Matrix.mul_assoc, hρ2]
  have hDD : D * Dᴴ = pauli σ * ρ * pauli σ - t • (pauli σ * ρ) - t • (ρ * pauli σ) + ρ := by
    rw [hDh, hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      smul_smul, htt, one_smul]
    simp only [Matrix.mul_assoc, hρ2', hρ2]
    abel
  have hzero : trace (D * Dᴴ) = 0 := by
    rw [hDD]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_mul_comm (pauli σ * ρ) (pauli σ), ← Matrix.mul_assoc, hPP, Matrix.one_mul,
      htr, htr2, ← htdef, htt]
    ring
  have hD0 : D = 0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hzero
  exact sub_eq_zero.mp hD0

theorem tval (ψ : EuclideanSpace ℂ (Qubits n)) (hst : IsStabilizerState ψ) (σ : Fin n → Pauli)
    (h0 : trace (pauli σ * pureDensity ψ) ≠ 0) :
    trace (pauli σ * pureDensity ψ) = 1 ∨ trace (pauli σ * pureDensity ψ) = -1 := by
  rcases stab_values ψ hst σ with h | h | h
  · exact absurd h h0
  · exact Or.inl h
  · exact Or.inr h

theorem t_mul (q0 : Fin n) (ψ : EuclideanSpace ℂ (Qubits n)) (hst : IsStabilizerState ψ)
    (σ τ : Fin n → Pauli) (hσ : σ ∈ Gs q0) (hτ : τ ∈ Gs q0)
    (hσ0 : trace (pauli σ * pureDensity ψ) ≠ 0) (hτ0 : trace (pauli τ * pureDensity ψ) ≠ 0) :
    trace (pauli (fun q => pm (σ q) (τ q)) * pureDensity ψ) =
      trace (pauli σ * pureDensity ψ) * trace (pauli τ * pureDensity ψ) := by
  have eσ := eigen ψ hst.1 σ (tval ψ hst σ hσ0)
  have eτ := eigen ψ hst.1 τ (tval ψ hst τ hτ0)
  have hρtr : trace (pureDensity ψ) = 1 := EA2.pd_trace_one ψ hst.1
  generalize htσ : trace (pauli σ * pureDensity ψ) = tσ at eσ hσ0 ⊢
  generalize htτ : trace (pauli τ * pureDensity ψ) = tτ at eτ hτ0 ⊢
  have hm1 : pauli σ * pauli τ =
      ipow (∑ q, (Pauli.mul (σ q) (τ q)).1) • pauli (fun q => pm (σ q) (τ q)) := by
    have h := toMatrix_mul (⟨0, σ⟩ : PauliString n) ⟨0, τ⟩
    have e : (⟨0, σ⟩ : PauliString n).mul ⟨0, τ⟩ =
        ⟨∑ q, (Pauli.mul (σ q) (τ q)).1, fun q => pm (σ q) (τ q)⟩ := by
      simp only [PauliString.mul, zero_add]; rfl
    calc pauli σ * pauli τ = (⟨∑ q, (Pauli.mul (σ q) (τ q)).1, fun q => pm (σ q) (τ q)⟩ :
          PauliString n).toMatrix := by rw [← e]; exact h
      _ = _ := toMatrix_eq _
  have hm2 : pauli τ * pauli σ =
      ipow (∑ q, (Pauli.mul (τ q) (σ q)).1) • pauli (fun q => pm (σ q) (τ q)) := by
    have h := toMatrix_mul (⟨0, τ⟩ : PauliString n) ⟨0, σ⟩
    have e : (⟨0, τ⟩ : PauliString n).mul ⟨0, σ⟩ =
        ⟨∑ q, (Pauli.mul (τ q) (σ q)).1, fun q => pm (σ q) (τ q)⟩ := by
      simp only [PauliString.mul, zero_add]
      congr 1
      funext q; exact pm_comm _ _
    calc pauli τ * pauli σ = (⟨∑ q, (Pauli.mul (τ q) (σ q)).1, fun q => pm (σ q) (τ q)⟩ :
          PauliString n).toMatrix := by rw [← e]; exact h
      _ = _ := toMatrix_eq _
  have hσG := (mem_Gs q0 σ).mp hσ
  have hτG := (mem_Gs q0 τ).mp hτ
  have hsum1 : ∑ q, (Pauli.mul (σ q) (τ q)).1 = (Pauli.mul (σ q0) (τ q0)).1 := by
    rw [Finset.sum_eq_single q0]
    · intro q _ hq; exact (ph_IZ _ _ (hσG q hq) (hτG q hq)).1
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum2 : ∑ q, (Pauli.mul (τ q) (σ q)).1 = (Pauli.mul (τ q0) (σ q0)).1 := by
    rw [Finset.sum_eq_single q0]
    · intro q _ hq; exact (ph_IZ _ _ (hτG q hq) (hσG q hq)).1
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA : pauli σ * pauli τ * pureDensity ψ = (tσ * tτ) • pureDensity ψ := by
    rw [Matrix.mul_assoc, eτ, Matrix.mul_smul, eσ, smul_smul, mul_comm]
  have hB : pauli τ * pauli σ * pureDensity ψ = (tσ * tτ) • pureDensity ψ := by
    rw [Matrix.mul_assoc, eσ, Matrix.mul_smul, eτ, smul_smul]
  have htrA := congrArg trace hA
  have htrB := congrArg trace hB
  rw [hm1, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, hρtr, smul_eq_mul,
    smul_eq_mul, mul_one, hsum1] at htrA
  rw [hm2, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, hρtr, smul_eq_mul,
    smul_eq_mul, mul_one, hsum2] at htrB
  have hprod : tσ * tτ ≠ 0 := mul_ne_zero hσ0 hτ0
  have hstar : trace (pauli (fun q => pm (σ q) (τ q)) * pureDensity ψ) ≠ 0 := by
    intro h; rw [h, mul_zero] at htrA; exact hprod htrA.symm
  have hph : ipow (Pauli.mul (σ q0) (τ q0)).1 = ipow (Pauli.mul (τ q0) (σ q0)).1 :=
    mul_right_cancel₀ hstar (htrA.trans htrB.symm)
  rw [phase_comm _ _ hph, ipow_zero, one_mul] at htrA
  exact htrA

theorem pm_mem (q0 : Fin n) (σ τ : Fin n → Pauli) (hσ : σ ∈ Gs q0) (hτ : τ ∈ Gs q0) :
    (fun q => pm (σ q) (τ q)) ∈ Gs q0 := by
  rw [mem_Gs] at hσ hτ ⊢
  intro q hq
  exact (ph_IZ _ _ (hσ q hq) (hτ q hq)).2

theorem sum_nonneg (q0 : Fin n) (ψ : EuclideanSpace ℂ (Qubits n)) (hst : IsStabilizerState ψ) :
    0 ≤ (∑ σ ∈ Gs q0, trace (pauli σ * pureDensity ψ)).re := by
  classical
  set t : (Fin n → Pauli) → ℂ := fun σ => trace (pauli σ * pureDensity ψ) with htdef
  set V := (Gs q0).filter (fun σ => t σ ≠ 0) with hV
  have hsV : ∑ σ ∈ Gs q0, t σ = ∑ σ ∈ V, t σ := by
    rw [hV, Finset.sum_filter_ne_zero]
  show 0 ≤ (∑ σ ∈ Gs q0, t σ).re
  rw [hsV]
  by_cases hall : ∀ σ ∈ V, t σ = 1
  · rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  · push_neg at hall
    obtain ⟨σ₀, hσ₀V, hσ₀1⟩ := hall
    have hσ₀G : σ₀ ∈ Gs q0 := (Finset.mem_filter.mp hσ₀V).1
    have hσ₀0 : t σ₀ ≠ 0 := (Finset.mem_filter.mp hσ₀V).2
    have hneg : t σ₀ = -1 := by
      rcases tval ψ hst σ₀ hσ₀0 with h | h
      · exact absurd h hσ₀1
      · exact h
    have hmapV : ∀ σ ∈ V, (fun q => pm (σ₀ q) (σ q)) ∈ V := by
      intro σ hσ
      have hσG : σ ∈ Gs q0 := (Finset.mem_filter.mp hσ).1
      have hσ0 : t σ ≠ 0 := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨pm_mem q0 σ₀ σ hσ₀G hσG, ?_⟩
      show trace (pauli (fun q => pm (σ₀ q) (σ q)) * pureDensity ψ) ≠ 0
      rw [t_mul q0 ψ hst σ₀ σ hσ₀G hσG hσ₀0 hσ0]
      exact mul_ne_zero hσ₀0 hσ0
    have hbij : ∑ σ ∈ V, t (fun q => pm (σ₀ q) (σ q)) = ∑ σ ∈ V, t σ := by
      apply Finset.sum_nbij' (fun σ => fun q => pm (σ₀ q) (σ q)) (fun σ => fun q => pm (σ₀ q) (σ q))
      · intro σ hσ; exact hmapV σ hσ
      · intro σ hσ; exact hmapV σ hσ
      · intro σ _; funext q; exact pm_inv _ _
      · intro σ _; funext q; exact pm_inv _ _
      · intro σ _; rfl
    have hmul : ∑ σ ∈ V, t (fun q => pm (σ₀ q) (σ q)) = t σ₀ * ∑ σ ∈ V, t σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      exact t_mul q0 ψ hst σ₀ σ hσ₀G (Finset.mem_filter.mp hσ).1 hσ₀0 (Finset.mem_filter.mp hσ).2
    rw [hbij, hneg] at hmul
    have h0 : ∑ σ ∈ V, t σ = 0 := by linear_combination hmul / 2
    rw [h0]; simp

theorem Aw_pos (q0 : Fin n) (ψ : EuclideanSpace ℂ (Qubits n)) (hst : IsStabilizerState ψ) :
    0 ≤ (trace (Aw q0 * pureDensity ψ)).re := by
  have hp := parseval (Aw q0) (pureDensity ψ)
  simp only [trace_pauli_Aw, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at hp
  have h : trace (Aw q0 * pureDensity ψ) =
      ((2 : ℂ) ^ n)⁻¹ * ∑ σ ∈ Gs q0, trace (pauli σ * pureDensity ψ) := by
    rw [hp, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]
  rw [h, show ((2 : ℂ) ^ n)⁻¹ = (((2 : ℝ) ^ n)⁻¹ : ℝ) by push_cast; ring, Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (sum_nonneg q0 ψ hst)

theorem Aw_mem (q0 : Fin n) : Aw q0 ∈ Lambda n := by
  refine ⟨Aw_herm q0, Aw_trace q0, ?_⟩
  rintro _ ⟨ψ, hst, rfl⟩
  exact Aw_pos q0 ψ hst

theorem Q_ge_two (hn : 1 ≤ n) : 2 ≤ Q n := by
  have h := le_csSup (EA2.Qset_bdd (n := n)) ⟨Aw ⟨0, hn⟩, Aw_mem ⟨0, hn⟩, rfl⟩
  rw [Aw_sq] at h
  exact h

end WIT

open scoped ComplexOrder

/-- Theorem 1 (purity threshold and inradius bounds), arXiv:2609.03944v3, p. 3, with
`a∗ = 1/2.181847`. -/
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∀ ρ : Mat n, ρ.PosSemidef → ρ.trace = 1 →
      (ρ * ρ).trace.re ≤ 1 / ((2 : ℝ) ^ n - aStar) → ρ ∈ STAB n) ∧
    Real.sqrt (aStar / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - aStar))) ≤ inradius (K n) ∧
    inradius (K n) ≤ Real.sqrt (0.5 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 0.5))) := by
  obtain ⟨_, hQ⟩ := StabPolytopeMagic.eq_A12 n hn
  have hQ2 := WIT.Q_ge_two hn
  have hrin : inradius (K n) = 1 / Real.sqrt (2 ^ n * (2 ^ n * Q n - 1)) := by
    rw [EA2.inradius_eq hn, EA2.sSup_norms hn]; rfl
  have haS : aStar = 1 / 2.181847 := rfl
  have hd2 : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have ha0 : 0 < aStar := by rw [haS]; norm_num
  have ha1 : aStar < 1 := by rw [haS]; norm_num
  have haQ : aStar * Q n < 1 := by
    have := mul_lt_mul_of_pos_left hQ ha0
    rwa [mul_inv_cancel₀ ha0.ne'] at this
  have hX : 0 < (2 : ℝ) ^ n * (2 ^ n * Q n - 1) := by
    have : (0 : ℝ) < 2 ^ n * Q n - 1 := by nlinarith
    positivity
  -- (b): the lower inradius bound
  have hb : Real.sqrt (aStar / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - aStar))) ≤ inradius (K n) := by
    rw [hrin, one_div, ← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    have hden : 0 < (2 : ℝ) ^ n * ((2 : ℝ) ^ n - aStar) := by
      have : (0 : ℝ) < 2 ^ n - aStar := by linarith
      positivity
    rw [div_le_iff₀ hden, inv_mul_eq_div, le_div_iff₀ hX]
    have hd0 : (0 : ℝ) < 2 ^ n * 2 ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left haQ.le hd0.le]
  refine ⟨?_, hb, ?_⟩
  · -- (a): the purity threshold
    intro ρ hρ htr hpur
    have hρh : ρ.IsHermitian := hρ.1
    set y := pauliCoord n (ρ - maxMixed n) with hy
    have hyn : ‖y‖ ≤ inradius (K n) := by
      have h1 := EA2.pc_norm_sq (hρh.sub EA2.mm_herm)
      rw [Matrix.trace_sub, htr, EA2.mm_trace, sub_self, Complex.zero_re] at h1
      have h2 : (trace ((ρ - maxMixed n) * (ρ - maxMixed n))).re = (trace (ρ * ρ)).re - 1 / 2 ^ n := by
        unfold maxMixed
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, htr, EA2.trace_one_mat, smul_eq_mul]
        rw [show ((2 : ℂ) ^ n)⁻¹ = (((2 : ℝ) ^ n)⁻¹ : ℝ) by push_cast; ring]
        simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.one_im]
        have : ((2 : ℂ) ^ n).re = 2 ^ n := by
          rw [show ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
        have him : ((2 : ℂ) ^ n).im = 0 := by
          rw [show ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
        simp only [this, him]
        field_simp
        ring
      rw [h2] at h1
      have hy2 : ‖y‖ ^ 2 ≤ aStar / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - aStar)) := by
        rw [hy, h1]
        have hda : (0 : ℝ) < 2 ^ n - aStar := by linarith
        have e : aStar / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - aStar)) =
            1 / ((2 : ℝ) ^ n - aStar) - 1 / 2 ^ n := by
          field_simp; ring
        rw [e]
        have : (0 : ℝ) ^ 2 / 2 ^ n = 0 := by simp
        rw [this, sub_zero]
        linarith
      calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (aStar / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - aStar))) := Real.sqrt_le_sqrt hy2
        _ ≤ inradius (K n) := hb
    have hmem : y ∈ K n := by
      apply EA2.ball_sub hn
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [← EA2.inradius_eq hn]
      exact hyn
    obtain ⟨_, ⟨σ, hσ, rfl⟩, hσy⟩ := hmem
    obtain ⟨hσh, hσt⟩ := EA2.STAB_herm_tr hσ
    have heq : σ - maxMixed n = ρ - maxMixed n := by
      rw [← EA2.Mof_pc (hσh.sub EA2.mm_herm) (by rw [Matrix.trace_sub, hσt, EA2.mm_trace, sub_self]),
        hσy, hy, EA2.Mof_pc (hρh.sub EA2.mm_herm)
          (by rw [Matrix.trace_sub, htr, EA2.mm_trace, sub_self])]
    have : σ = ρ := sub_left_injective heq
    rw [← this]; exact hσ
  · -- (c): the upper inradius bound
    rw [hrin, one_div, ← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    have hden : 0 < (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 0.5) := by
      have : (0 : ℝ) < 2 ^ n - 0.5 := by linarith
      positivity
    rw [le_div_iff₀ hden, inv_mul_eq_div, div_le_iff₀ hX]
    nlinarith
