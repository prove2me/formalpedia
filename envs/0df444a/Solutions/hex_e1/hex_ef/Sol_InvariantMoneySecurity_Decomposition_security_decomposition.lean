-- Prove2me | solution 1 for InvariantMoneySecurity.Decomposition.security_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:03:09.303869+00:00
-- url     : https://prove2.me/submissions/c4920d0b-8bd1-4b9d-ab18-cd9f0b9db3d1

import Theorems.hex_aa.hex_86.Thm_InvariantMoneySecurity_Decomposition_measure_first_equivalence
import Theorems.hex_69.hex_34.Thm_InvariantMoneySecurity_Decomposition_Infra_circuit_run_density
import Theorems.hex_8b.hex_68.Thm_InvariantMoneySecurity_Decomposition_Infra_joint_acceptance_facts
import Theorems.hex_09.hex_dc.Thm_InvariantMoneySecurity_Decomposition_Infra_qpt_measure
set_option autoImplicit false
open scoped ComplexOrder

namespace InvariantMoneySecurity.Decomposition.MF67
open InvariantMoneySecurity.Decomposition

theorem appendBits_eq_iff {a b : ℕ} (X : Bits (a + b)) (u : Bits a) (v : Bits b) :
    X = appendBits u v ↔
      (fun j => X (Fin.castAdd b j)) = u ∧ (fun j => X (Fin.natAdd a j)) = v := by
  constructor
  · rintro rfl
    exact ⟨funext fun j => by simp [appendBits], funext fun j => by simp [appendBits]⟩
  · rintro ⟨h1, h2⟩
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp [appendBits, ← h1]
    · simp [appendBits, ← h2]

theorem cqi_basis {a b : ℕ} (p : Bits a) (x : Bits b) :
    classicalQuantumInput p (ketbra (basisVector x)) = ketbra (basisVector (appendBits p x)) := by
  funext X Y
  simp only [classicalQuantumInput, ketbra, basisVector, appendBits_eq_iff]
  by_cases hX : (fun j => X (Fin.castAdd b j)) = p <;>
    by_cases hY : (fun j => Y (Fin.castAdd b j)) = p <;> simp [hX, hY]

theorem ketbra_basis_density {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    (ketbra (basisVector a)).PosSemidef ∧ (ketbra (basisVector a)).trace = 1 := by
  constructor
  · have h := Matrix.posSemidef_vecMulVec_self_star (basisVector a)
    convert h using 1
    funext x y
    simp [ketbra, Matrix.vecMulVec_apply, Pi.star_apply]
  · simp [Matrix.trace, ketbra, basisVector]

theorem card_object_pos {n : ℕ} (D : FiniteScheme n) : (0 : ℝ) < (D.ground.card : ℝ) := by
  exact_mod_cast D.ground_nonempty.card_pos

/-! ### Linearity -/

theorem run_sum {i o : ℕ} (C : Circuit i o) {ι : Type} (s : Finset ι)
    (c : ι → ℂ) (ρ : ι → Matrix (Bits i) (Bits i) ℂ) :
    C.run (∑ y ∈ s, c y • ρ y) = ∑ y ∈ s, c y • C.run (ρ y) := by
  have hσ : C.operator * (C.initializer * (∑ y ∈ s, c y • ρ y) * C.initializer.conjTranspose) *
      C.operator.conjTranspose = ∑ y ∈ s, c y • (C.operator * (C.initializer * ρ y *
        C.initializer.conjTranspose) * C.operator.conjTranspose) := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hl : ∀ (P : Prop) [Decidable P] (f : ι → ℂ),
      (if P then ∑ j ∈ s, c j * f j else 0) = ∑ j ∈ s, c j * (if P then f j else 0) := by
    intro P _ f; split_ifs <;> simp
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  simp only [Circuit.run]
  simp only [hσ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hl, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_comm

theorem born_sum {α : Type} [Fintype α] (E : Matrix α α ℂ) {ι : Type} (s : Finset ι)
    (c : ι → ℝ) (ρ : ι → Matrix α α ℂ) :
    born E (∑ y ∈ s, ((c y : ℝ) : ℂ) • ρ y) = ∑ y ∈ s, c y * born E (ρ y) := by
  unfold born
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem joint_sum {n : ℕ} (D : FiniteScheme n) (p : Bits D.serialBits) (r : ℕ) {ι : Type}
    (s : Finset ι) (c : ι → ℝ) (ρ : ι → Matrix (Bits (n + n)) (Bits (n + n)) ℂ) :
    D.jointAcceptance p r (∑ y ∈ s, ((c y : ℝ) : ℂ) • ρ y) =
      ∑ y ∈ s, c y * D.jointAcceptance p r (ρ y) := by
  unfold FiniteScheme.jointAcceptance
  exact born_sum _ s c ρ

/-! ### Measuring the banknote reproduces the measured mint -/

theorem dephase_cqi {a b : ℕ} (p : Bits a) (v : Bits b → ℂ) :
    dephase (classicalQuantumInput p (ketbra v)) =
      ∑ y : Bits b, (((‖v y‖ ^ 2 : ℝ)) : ℂ) • classicalQuantumInput p (ketbra (basisVector y)) := by
  funext X Y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dephase, classicalQuantumInput,
    ketbra, basisVector]
  by_cases hXY : X = Y
  · subst hXY
    by_cases hp : (fun j => X (Fin.castAdd b j)) = p
    · simp only [hp, and_self, if_true]
      rw [Finset.sum_eq_single (fun j => X (Fin.natAdd a j))]
      · simp only [if_true, star_one, mul_one]
        rw [show star (v fun j => X (Fin.natAdd a j)) =
          (starRingEnd ℂ) (v fun j => X (Fin.natAdd a j)) from rfl, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    · simp [hp]
  · simp only [hXY, if_false]
    symm
    apply Finset.sum_eq_zero
    intro y _
    by_cases hp : (fun j => X (Fin.castAdd b j)) = p ∧ (fun j => Y (Fin.castAdd b j)) = p
    · rw [if_pos hp]
      by_cases h1 : (fun j => X (Fin.natAdd a j)) = y
      · by_cases h2 : (fun j => Y (Fin.natAdd a j)) = y
        · exfalso; apply hXY
          rw [(appendBits_eq_iff X p y).2 ⟨hp.1, h1⟩, (appendBits_eq_iff Y p y).2 ⟨hp.2, h2⟩]
        · simp [h2]
      · simp [h1]
    · rw [if_neg hp]; simp

theorem norm_banknote_sq {n : ℕ} (D : FiniteScheme n) (p : Bits D.serialBits) (y : Bits n) :
    ‖D.banknote p y‖ ^ 2 = if y ∈ D.level p then ((D.level p).card : ℝ)⁻¹ else 0 := by
  unfold FiniteScheme.banknote uniformVector
  split_ifs with h
  · have hc : (0 : ℝ) < (D.level p).card := by exact_mod_cast Finset.card_pos.2 ⟨y, h⟩
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hc.le]
  · simp

/-- Regrouping the mint average: sum over the level set of the minted serial. -/
theorem mint_regroup {n : ℕ} (D : FiniteScheme n) (g : Bits D.serialBits → Bits n → ℝ) :
    D.mintAverage (fun p _ => ∑ y : Bits n,
        (if y ∈ D.level p then ((D.level p).card : ℝ)⁻¹ else 0) * g p y) =
      D.mintAverage (fun p x => g p x.val) := by
  unfold FiniteScheme.mintAverage
  congr 1
  classical
  -- level sets as images of fibres of the invariant
  have hlevel : ∀ p, D.level p =
      (Finset.univ.filter (fun z : D.Object => D.invariant z = p)).map
        (Function.Embedding.subtype _) := by
    intro p
    ext y
    simp only [FiniteScheme.level, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hy, h, hI⟩; exact ⟨⟨y, hy⟩, hI, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, z.2, hz⟩
  have hinner : ∀ p, ∑ y : Bits n,
      (if y ∈ D.level p then ((D.level p).card : ℝ)⁻¹ else 0) * g p y =
      ∑ z : D.Object, (if D.invariant z = p then
        ((Finset.univ.filter (fun z' : D.Object => D.invariant z' = p)).card : ℝ)⁻¹ else 0) *
          g p z.val := by
    intro p
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, hlevel p, Finset.sum_map, Finset.card_map,
      ← Finset.sum_filter]
    rfl
  simp only [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hfib : ∀ x : D.Object, (if D.invariant z = D.invariant x then
      ((Finset.univ.filter (fun z' : D.Object => D.invariant z' = D.invariant x)).card : ℝ)⁻¹
        else 0) * g (D.invariant x) z.val =
      (if D.invariant x = D.invariant z then
      ((Finset.univ.filter (fun z' : D.Object => D.invariant z' = D.invariant z)).card : ℝ)⁻¹ *
        g (D.invariant z) z.val else 0) := by
    intro x
    by_cases h : D.invariant x = D.invariant z
    · rw [if_pos h.symm, if_pos h, h]
    · rw [if_neg (Ne.symm h), if_neg h, zero_mul]
  simp only [hfib]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (0 : ℝ) < (Finset.univ.filter (fun z' : D.Object => D.invariant z' = D.invariant z)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨z, by simp⟩
  field_simp

theorem win_measure_eq (D : Scheme) (A A' : D.Forger)
    (hA' : ∀ n ρ, A'.run n ρ = A.run n (dephase ρ)) (n : ℕ) :
    D.win A' n = D.winMeasured A n := by
  unfold Scheme.win Scheme.winMeasured
  have : ∀ p : Bits (D.data n).serialBits,
      (D.data n).jointAcceptance p (D.rounds n)
        (A'.run n (classicalQuantumInput p (ketbra ((D.data n).banknote p)))) =
      ∑ y : Bits n, (if y ∈ (D.data n).level p then (((D.data n).level p).card : ℝ)⁻¹ else 0) *
        (D.data n).jointAcceptance p (D.rounds n)
          (A.run n (classicalQuantumInput p (ketbra (basisVector y)))) := by
    intro p
    rw [hA', dephase_cqi]
    unfold QPT.run
    rw [run_sum, joint_sum]
    simp only [norm_banknote_sq]
  simp only [this]
  exact mint_regroup (D.data n) (fun p y => (D.data n).jointAcceptance p (D.rounds n)
    (A.run n (classicalQuantumInput p (ketbra (basisVector y)))))

theorem winMeasured_nonneg (D : Scheme) (A : D.Forger) (n : ℕ) : 0 ≤ D.winMeasured A n := by
  unfold Scheme.winMeasured FiniteScheme.mintAverage
  apply mul_nonneg (inv_nonneg.2 (card_object_pos _).le)
  apply Finset.sum_nonneg
  intro x _
  dsimp only
  rw [cqi_basis]
  have hd := Infra.circuit_run_density (A.circuit n) _
    (ketbra_basis_density (appendBits ((D.data n).invariant x) x.val)).1
    (ketbra_basis_density (appendBits ((D.data n).invariant x) x.val)).2
  exact ((Infra.joint_acceptance_facts (D.data n) _ (D.rounds n)).1 _ hd.1).1

theorem posPoly_mul {q q' : Polynomial ℝ} (hq : PositivePolynomial q) (hq' : PositivePolynomial q') :
    PositivePolynomial (q * q') := fun n => by
  rw [Polynomial.eval_mul]; exact mul_pos (hq n) (hq' n)

end InvariantMoneySecurity.Decomposition.MF67

open InvariantMoneySecurity.Decomposition InvariantMoneySecurity.Decomposition.MF67 in
theorem solution (D : Scheme) :
    (¬ D.Preparation → ¬ D.Secure) ∧
    (D.RapidMixing → (¬ D.Secure ↔ (¬ D.Preparation ∨ ¬ D.Transfer))) := by
  have hmeas : ∀ A : D.Forger, ∃ A' : D.Forger, D.win A' = D.winMeasured A := by
    intro A
    obtain ⟨A', hA'⟩ := Infra.qpt_measure A
    exact ⟨A', funext (win_measure_eq D A A' hA')⟩
  have h1 : ¬ D.Preparation → ¬ D.Secure := by
    intro hP hS
    obtain ⟨A, hA⟩ := (measure_first_equivalence D).1 hP
    obtain ⟨A', hA'⟩ := hmeas A
    apply hA
    rw [← hA']
    exact hS A'
  refine ⟨h1, fun hRM => ⟨fun hS => ?_, ?_⟩⟩
  · by_contra h
    push Not at h
    obtain ⟨hP, q, hq, hT⟩ := h
    apply hS
    intro A
    obtain ⟨B, ν, hν0, hνneg, hineq⟩ := hT A
    have hBneg : Negligible (D.winMeasured B) := by
      by_contra hB
      exact ((measure_first_equivalence D).2 hRM).1 ⟨B, hB⟩ hP
    intro q' hq'
    have h2 : PositivePolynomial (Polynomial.C 2 * (q * q')) := fun n => by
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_pos (by norm_num) (posPoly_mul hq hq' n)
    have h3 : PositivePolynomial (Polynomial.C 2 * q') := fun n => by
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_pos (by norm_num) (hq' n)
    obtain ⟨N1, hN1⟩ := hBneg _ h2
    obtain ⟨N2, hN2⟩ := hνneg _ h3
    refine ⟨max 1 (max N1 N2), fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_left hn
    have e1 := hN1 n (le_of_max_le_left (le_of_max_le_right hn))
    have e2 := hN2 n (le_of_max_le_right (le_of_max_le_right hn))
    have hi := hineq n hn1
    simp only [Polynomial.eval_mul, Polynomial.eval_C] at e1 e2
    have hqn := hq n
    have hq'n := hq' n
    set a := q.eval (n : ℝ)
    set b := q'.eval (n : ℝ)
    have k1 : a * D.winMeasured B n < 1 / (2 * b) := by
      have : a * D.winMeasured B n < a * (1 / (2 * (a * b))) := mul_lt_mul_of_pos_left e1 hqn
      calc a * D.winMeasured B n < a * (1 / (2 * (a * b))) := this
        _ = 1 / (2 * b) := by field_simp
    have k2 : 1 / (2 * b) + 1 / (2 * b) = 1 / b := by field_simp; ring
    linarith
  · rintro (hP | hT)
    · exact h1 hP
    · intro hS
      apply hT
      refine ⟨1, fun n => by simp, fun A => ⟨A, fun n => max (D.win A n) 0,
        fun n => le_max_right _ _, ?_, fun n _ => ?_⟩⟩
      · intro q hq
        obtain ⟨N, hN⟩ := hS A q hq
        exact ⟨N, fun n hn => max_lt (hN n hn) (by have := hq n; positivity)⟩
      · have := winMeasured_nonneg D A n
        simp only [Polynomial.eval_one, one_mul]
        linarith [le_max_left (D.win A n) 0]
