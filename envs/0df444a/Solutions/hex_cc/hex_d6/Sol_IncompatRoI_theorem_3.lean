-- Prove2me | solution 1 for IncompatRoI.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:59:17.480224+00:00
-- url     : https://prove2.me/submissions/11ecd833-17ec-40d2-aa86-9248bb03c3ee

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
import Theorems.hex_a4.hex_7b.Thm_IncompatRoI_theorem_1
import Theorems.hex_5d.hex_8c.Thm_IncompatRoI_roi_reduction
import Theorems.hex_2e.hex_89.Thm_IncompatRoI_proposition_4
import Theorems.hex_b1.hex_f7.Thm_IncompatRoI_eq_E1_bound
import Theorems.hex_31.hex_3b.Thm_HKOT23_LocalTraceNorm_hermitian_traceNorm_triangle

open scoped Matrix ComplexOrder MatrixOrder Kronecker

open IncompatRoI

set_option linter.unusedSectionVars false

/-- The map with Choi operator `C`: `ρ ↦ Σ_{r,r'} ρ_{rr'} C_{(·,r),(·,r')}`. -/
private noncomputable def choiInvP5 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (C : Matrix (B × A) (B × A) ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ := Matrix.of fun b b' => ∑ r, ∑ r', ρ r r' * C (b, r) (b', r')
  map_add' ρ σ := by
    ext b b'
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext b b'
    simp [Finset.mul_sum, mul_assoc]

section P5

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma choiInvP5_apply (C : Matrix (B × A) (B × A) ℂ) (ρ : Matrix A A ℂ) (b b' : B) :
    choiInvP5 C ρ b b' = ∑ r, ∑ r', ρ r r' * C (b, r) (b', r') := rfl

private lemma choi_choiInvP5 (C : Matrix (B × A) (B × A) ℂ) : choi (choiInvP5 C) = C := by
  ext p q
  simp only [choi, Matrix.of_apply, choiInvP5_apply, Matrix.single_apply]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

private lemma choiInvP5_choi (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : choiInvP5 (choi Ψ) = Ψ := by
  apply LinearMap.ext
  intro ρ
  ext b b'
  rw [choiInvP5_apply]
  conv_rhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum, Matrix.sum_apply, choi, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun r' _ => ?_))
  rw [show Matrix.single r r' (ρ r r') = ρ r r' • Matrix.single r r' (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma choi_sum {X : Type} [Fintype X] (I : X → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) :
    choi (∑ x, I x) = ∑ x, choi (I x) := by
  ext p q
  simp [choi, LinearMap.sum_apply, Matrix.sum_apply]

private lemma choiInvP5_sum {X : Type} [Fintype X] (C : X → Matrix (B × A) (B × A) ℂ) :
    ∑ x, choiInvP5 (C x) = choiInvP5 (∑ x, C x) := by
  apply LinearMap.ext
  intro ρ
  ext b b'
  simp only [LinearMap.sum_apply, Matrix.sum_apply, choiInvP5_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]

private lemma trace_choiInvP5 (C : Matrix (B × A) (B × A) ℂ) (ρ : Matrix A A ℂ) :
    (choiInvP5 C ρ).trace = ∑ r, ∑ r', ρ r r' * ptraceLeft C r r' := by
  simp only [Matrix.trace, Matrix.diag, choiInvP5_apply, ptraceLeft, Matrix.of_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]

private lemma choi_psd_of_CP (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΨ : IsCP Ψ) :
    (choi Ψ).PosSemidef := by
  let e := Fintype.equivFin A
  let w : (A × Fin (Fintype.card A)) → ℂ := fun p => if p.1 = e.symm p.2 then 1 else 0
  have hΩ : (Matrix.vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have h := hΨ (Fintype.card A) _ hΩ
  have heq : choi Ψ = (ampliate (Fin (Fintype.card A)) Ψ (Matrix.vecMulVec w (star w))).submatrix
      (Prod.map id e) (Prod.map id e) := by
    ext p q
    simp only [Matrix.submatrix_apply, Prod.map, ampliate, choi, Matrix.of_apply, id]
    have hm : Matrix.single p.2 q.2 (1 : ℂ) = Matrix.of fun a a' =>
        Matrix.vecMulVec w (star w) (a, e p.2) (a', e q.2) := by
      ext a a'
      simp only [Matrix.of_apply, Matrix.vecMulVec_apply, w, Matrix.single_apply, Pi.star_apply,
        Equiv.symm_apply_apply]
      by_cases h1 : a = p.2 <;> by_cases h2 : a' = q.2 <;> simp [h1, h2, eq_comm]
    rw [hm]
  rw [heq]
  exact h.submatrix _

/-- Entries of the congruence `K_iᴴ C K_i` used for complete positivity. -/
private lemma congr_entry (C : Matrix (B × A) (B × A) ℂ) {k : ℕ} (u : A × Fin k → ℂ)
    (p q : B × Fin k) :
    ((Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (u (s.2, t.2)) else 0)ᴴ *
        C * (Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (u (s.2, t.2)) else 0))
        p q =
      ∑ r, ∑ r', u (r, p.2) * C (p.1, r) (q.1, r') * star (u (r', q.2)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp only [apply_ite star, star_star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  have hin : ∀ (y : B) (z : A), (∑ x2 : B, ∑ x3 : A, if x2 = p.1 then u (x3, p.2) * C (x2, x3) (y, z)
      else 0) = ∑ x3 : A, u (x3, p.2) * C (p.1, x3) (y, z) := by
    intro y z
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hin, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma CP_of_psd (C : Matrix (B × A) (B × A) ℂ) (hC : C.PosSemidef) :
    IsCP (choiInvP5 C) := by
  intro k X hX
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  let K : Fin m → Matrix (B × A) (B × Fin k) ℂ := fun i =>
    Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (v i (s.2, t.2)) else 0
  have heq : ampliate (Fin k) (choiInvP5 C) X = ∑ i, (K i)ᴴ * C * K i := by
    ext p q
    rw [Matrix.sum_apply]
    simp only [K, congr_entry]
    simp only [ampliate, Matrix.of_apply, choiInvP5_apply, hv, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun r' _ => Finset.sum_congr rfl (fun i _ => by ring))
  rw [heq]
  exact Matrix.posSemidef_sum _ (fun i _ => hC.conjTranspose_mul_mul_same (K i))

end P5
section Pair

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- The joint outcome `(p, q)` as an element of the dependent product `Π j, ![P, Q] j`. -/
private def pj (p : P) (q : Q) : (j : Fin 2) → ![P, Q] j := (piFinTwoEquiv ![P, Q]).symm (p, q)

private lemma pj_zero (p : P) (q : Q) : pj p q 0 = p := rfl
private lemma pj_one (p : P) (q : Q) : pj p q 1 = q := rfl

private lemma pj_eta (f : (j : Fin 2) → ![P, Q] j) : pj (f 0) (f 1) = f :=
  (piFinTwoEquiv ![P, Q]).symm_apply_apply f

private lemma sum_pair {M : Type} [AddCommMonoid M] (g : ((j : Fin 2) → ![P, Q] j) → M) :
    ∑ f, g f = ∑ p : P, ∑ q : Q, g (pj p q) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (piFinTwoEquiv ![P, Q]) g (fun pq => g (pj pq.1 pq.2))
    (fun f => by simp only [pj]; rw [Prod.mk.eta, Equiv.symm_apply_apply])).trans rfl

private lemma update_pj_zero (p p' : P) (q : Q) :
    Function.update (pj p q) 0 p' = pj p' q := by
  funext j
  fin_cases j <;> rfl

private lemma update_pj_one (p : P) (q q' : Q) :
    Function.update (pj p q) 1 q' = pj p q' := by
  funext j
  fin_cases j <;> rfl

private lemma ptraceExcept_apply' {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (B i)] (i : Fin n)
    (Y : Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ) (b b' : B i) :
    ptraceExcept i Y b b' = ∑ x : ((j : Fin n) → B j), if x i = b then Y x (Function.update x i b') else 0 :=
  rfl

private lemma ptrace0 (Y : Matrix ((j : Fin 2) → ![P, Q] j) ((j : Fin 2) → ![P, Q] j) ℂ) (p p' : P) :
    ptraceExcept (B := ![P, Q]) 0 Y p p' = ∑ q : Q, Y (pj p q) (pj p' q) := by
  change (∑ x : ((j : Fin 2) → ![P, Q] j),
    @ite ℂ (x 0 = p) (pairDecEq 0 (x 0) p) (Y x (Function.update x 0 p')) 0) = _
  rw [sum_pair]
  simp only [pj_zero, update_pj_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single p]
  · exact if_pos rfl
  · intro b _ hb; exact if_neg hb
  · intro h; exact absurd (Finset.mem_univ p) h

private lemma ptrace1 (Y : Matrix ((j : Fin 2) → ![P, Q] j) ((j : Fin 2) → ![P, Q] j) ℂ) (q q' : Q) :
    ptraceExcept (B := ![P, Q]) 1 Y q q' = ∑ p : P, Y (pj p q) (pj p q') := by
  change (∑ x : ((j : Fin 2) → ![P, Q] j),
    @ite ℂ (x 1 = q) (pairDecEq 1 (x 1) q) (Y x (Function.update x 1 q')) 0) = _
  rw [sum_pair]
  simp only [pj_one, update_pj_one]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single q]
  · exact if_pos rfl
  · intro b _ hb; exact if_neg hb
  · intro h; exact absurd (Finset.mem_univ q) h

end Pair

/-! ## General facts on Choi operators -/

section Gen

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma choi_inj {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (h : choi Φ = choi Ψ) : Φ = Ψ := by
  rw [← choiInvP5_choi Φ, ← choiInvP5_choi Ψ, h]

private lemma isCP_iff (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : IsCP Φ ↔ (choi Φ).PosSemidef := by
  refine ⟨choi_psd_of_CP Φ, fun h => ?_⟩
  rw [← choiInvP5_choi Φ]
  exact CP_of_psd _ h

private lemma isTP_of_ptrace (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (h : ptraceLeft (choi Φ) = 1) :
    IsTP Φ := by
  intro ρ
  rw [← choiInvP5_choi Φ, trace_choiInvP5, h]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Matrix.trace, Matrix.diag]

private lemma ptrace_of_isTP (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (h : IsTP Φ) :
    ptraceLeft (choi Φ) = 1 := by
  ext r r'
  have h2 : ptraceLeft (choi Φ) r r' = (Φ (Matrix.single r r' 1)).trace := rfl
  rw [h2, h]
  by_cases hrr : r = r'
  · subst hrr; simp [Matrix.trace, Matrix.single_apply]
  · simp [Matrix.trace, Matrix.single_apply, Matrix.one_apply, hrr]

private lemma choi_smul_add (c r : ℂ) (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choi (c • (Φ + r • Ψ)) = c • (choi Φ + r • choi Ψ) := by
  ext p q
  simp [choi]
  ring

private lemma measChannel_apply' {X : Type} [Fintype X] [DecidableEq X]
    (E : X → Matrix A A ℂ) (N : Matrix A A ℂ) (y y' : X) :
    measChannel E N y y' = if y = y' then (E y * N).trace else 0 := by
  unfold measChannel
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smulRight_apply, LinearMap.comp_apply,
    Matrix.traceLinearMap_apply, LinearMap.mulLeft_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : y = y'
  · subst h; simp
  · simp only [h, if_false]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h rfl

private lemma choi_measChannel {X : Type} [Fintype X] [DecidableEq X] (E : X → Matrix A A ℂ)
    (x x' : X) (a a' : A) :
    choi (measChannel E) (x, a) (x', a') = if x = x' then E x a' a else 0 := by
  simp only [choi, Matrix.of_apply, measChannel_apply']
  split_ifs with h
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one,
      mul_zero]
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · rfl

private lemma measChannel_smul_add {X : Type} [Fintype X] [DecidableEq X] (c r : ℂ)
    (E M : X → Matrix A A ℂ) :
    c • (measChannel E + r • measChannel M) = measChannel (fun x => c • (E x + r • M x)) := by
  apply choi_inj
  rw [choi_smul_add]
  ext ⟨x, a⟩ ⟨x', a'⟩
  simp only [Matrix.smul_apply, Matrix.add_apply, choi_measChannel, smul_eq_mul]
  split_ifs <;> simp

private lemma isChannel_measChannel {X : Type} [Fintype X] [DecidableEq X]
    (M : X → Matrix A A ℂ) (hM : IsPOVM M) : IsChannel (measChannel M) := by
  constructor
  · rw [isCP_iff]
    -- block diagonal of the transposes
    have hsum : choi (measChannel M) = ∑ x, (Matrix.of fun (s : A) (t : X × A) =>
        if t.1 = x ∧ t.2 = s then (1 : ℂ) else 0)ᴴ * (M x)ᵀ *
        (Matrix.of fun (s : A) (t : X × A) => if t.1 = x ∧ t.2 = s then (1 : ℂ) else 0) := by
      ext ⟨x, a⟩ ⟨x', a'⟩
      rw [choi_measChannel, Matrix.sum_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.transpose_apply]
      simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
        mul_zero]
      by_cases hxx : x = x'
      · subst hxx
        rw [if_pos rfl, Finset.sum_eq_single x]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · rw [if_neg hxx]
        refine (Finset.sum_eq_zero fun y _ => ?_).symm
        by_cases hy : x = y
        · subst hy
          have hxx' : ¬ x' = x := fun h => hxx h.symm
          simp [hxx']
        · simp [hy]
    rw [hsum]
    exact Matrix.posSemidef_sum _ (fun x _ => ((hM.1 x).transpose).conjTranspose_mul_mul_same _)
  · apply isTP_of_ptrace
    ext a a'
    simp only [ptraceLeft, Matrix.of_apply, choi_measChannel]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have := congrArg (fun m => m a' a) hM.2
    simp only [Matrix.sum_apply, Matrix.one_apply] at this
    rw [this]
    by_cases h : a = a'
    · subst h; simp
    · simp [h, Ne.symm h]

end Gen

namespace T1W

section CPkit
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- conjugation `ρ ↦ W ρ W†` -/
noncomputable def conjMap (W : Matrix B A ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ := W * ρ * Wᴴ
  map_add' ρ σ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp

lemma conjMap_apply (W : Matrix B A ℂ) (ρ : Matrix A A ℂ) : conjMap W ρ = W * ρ * Wᴴ := rfl

lemma star_ite' (p : Prop) [Decidable p] (a : ℂ) :
    star (if p then a else 0) = if p then star a else 0 := by
  split_ifs <;> simp

lemma ampliate_conj (R : Type) [Fintype R] [DecidableEq R] (W : Matrix B A ℂ)
    (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (conjMap W) X = (W ⊗ₖ (1 : Matrix R R ℂ)) * X * (W ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  ext ⟨b, r⟩ ⟨b', r'⟩
  simp only [ampliate, conjMap_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, LinearMap.coe_mk,
    AddHom.coe_mk]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true, star_ite', star_one, star_zero, Finset.sum_mul]

lemma isCP_conj (W : Matrix B A ℂ) : IsCP (conjMap W) := by
  intro k X hX
  rw [ampliate_conj]
  exact hX.mul_mul_conjTranspose_same _

lemma ampliate_comp (R : Type) (Φ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ)
    (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (Φ.comp Ψ) X = ampliate R Φ (ampliate R Ψ X) := by
  ext p q
  simp only [ampliate, Matrix.of_apply, LinearMap.coe_comp, Function.comp_apply]
  congr 2

lemma isCP_comp (Φ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ) (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hΦ : IsCP Φ) (hΨ : IsCP Ψ) : IsCP (Φ.comp Ψ) := by
  intro k X hX
  rw [ampliate_comp]
  exact hΦ k _ (hΨ k X hX)

lemma ampliate_add (R : Type) (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (Φ + Ψ) X = ampliate R Φ X + ampliate R Ψ X := by
  ext p q; simp [ampliate]

lemma ampliate_smul (R : Type) (c : ℂ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (c • Φ) X = c • ampliate R Φ X := by
  ext p q; simp [ampliate]

lemma ampliate_sub (R : Type) (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (X : Matrix (A × R) (A × R) ℂ) :
    ampliate R (Φ - Ψ) X = ampliate R Φ X - ampliate R Ψ X := by
  ext p q; simp [ampliate]

lemma isCP_add (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΦ : IsCP Φ) (hΨ : IsCP Ψ) :
    IsCP (Φ + Ψ) := by
  intro k X hX
  rw [ampliate_add]
  exact (hΦ k X hX).add (hΨ k X hX)

lemma isCP_smul (c : ℝ) (hc : 0 ≤ c) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΦ : IsCP Φ) :
    IsCP ((c : ℂ) • Φ) := by
  intro k X hX
  rw [ampliate_smul]
  exact (hΦ k X hX).smul (by exact_mod_cast hc)

lemma isCP_zero : IsCP (0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) := by
  intro k X hX
  have : ampliate (Fin k) (⇑(0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) X = 0 := by
    ext p q; simp [ampliate]
  rw [this]; exact Matrix.PosSemidef.zero

lemma isCP_sum {ι : Type} (s : Finset ι) (Φ : ι → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ))
    (hΦ : ∀ i ∈ s, IsCP (Φ i)) : IsCP (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isCP_zero (A := A) (B := B))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isCP_add _ _ (hΦ a (Finset.mem_insert_self a s))
      (ih fun i hi => hΦ i (Finset.mem_insert_of_mem hi))

end CPkit


section Diamond
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma tn_nonneg {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) :
    0 ≤ WildeQIT.traceNorm M := by
  unfold WildeQIT.traceNorm
  have h : (CFC.sqrt (Mᴴ * M)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

lemma tn_psd {m : Type} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) (hX : X.PosSemidef) :
    WildeQIT.traceNorm X = X.trace.re := by
  unfold WildeQIT.traceNorm
  rw [hX.1.eq, CFC.sqrt_mul_self X (Matrix.nonneg_iff_posSemidef.mpr hX)]

lemma tn_neg {m : Type} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    WildeQIT.traceNorm (-X) = WildeQIT.traceNorm X := by
  unfold WildeQIT.traceNorm
  rw [Matrix.conjTranspose_neg, neg_mul_neg]

lemma diamond_neg (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : diamondNorm (-Φ) = diamondNorm Φ := by
  unfold diamondNorm
  congr 1
  ext t
  constructor
  · rintro ⟨k, ρ, hρ, rfl⟩
    refine ⟨k, ρ, hρ, ?_⟩
    have : ampliate (Fin k) (⇑(-Φ)) ρ = -ampliate (Fin k) Φ ρ := by ext p q; simp [ampliate]
    rw [this, tn_neg]
  · rintro ⟨k, ρ, hρ, rfl⟩
    refine ⟨k, ρ, hρ, ?_⟩
    have : ampliate (Fin k) (⇑(-Φ)) ρ = -ampliate (Fin k) Φ ρ := by ext p q; simp [ampliate]
    rw [this, tn_neg]

lemma diamond_nonneg (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : 0 ≤ diamondNorm Φ := by
  unfold diamondNorm
  apply Real.sSup_nonneg
  rintro t ⟨k, ρ, _, rfl⟩
  exact tn_nonneg _

lemma trace_ampliate (R : Type) [Fintype R] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΦ : IsTP Φ)
    (X : Matrix (A × R) (A × R) ℂ) : (ampliate R Φ X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, ampliate, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := hΦ (Matrix.of fun a a' => X (a, r) (a', r))
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply] at this
  exact this

lemma diamond_smul_sub_le (Λ N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ)
    (hN : IsChannel N) (c : ℝ) (hc : 0 ≤ c) :
    diamondNorm ((c : ℂ) • (Λ - N)) ≤ 2 * c := by
  unfold diamondNorm
  apply Real.sSup_le _ (by linarith)
  rintro t ⟨k, ρ, hρ, rfl⟩
  rw [ampliate_smul, ampliate_sub, smul_sub]
  have h1 := hΛ.1 k ρ hρ.1
  have h2 := hN.1 k ρ hρ.1
  have hc' : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
  have p1 := h1.smul hc'
  have p2 := h2.smul hc'
  have tri := HKOT23.LocalTraceNorm.hermitian_traceNorm_triangle _ _ p1.1 p2.1.neg
  rw [← sub_eq_add_neg, tn_neg, tn_psd _ p1, tn_psd _ p2, Matrix.trace_smul, Matrix.trace_smul,
    trace_ampliate _ _ hΛ.2, trace_ampliate _ _ hN.2, hρ.2] at tri
  simp only [smul_eq_mul, mul_one, Complex.ofReal_re] at tri
  linarith

end Diamond


section Marg
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- the swap involution on one coordinate -/
def swapAt (i : Fin n) (b c : B i) : ((j : Fin n) → B j) ≃ ((j : Fin n) → B j) where
  toFun x := Function.update x i (Equiv.swap b c (x i))
  invFun x := Function.update x i (Equiv.swap b c (x i))
  left_inv x := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]

noncomputable def Vz (i : Fin n) (z : (j : Fin n) → B j) : Matrix (B i) ((j : Fin n) → B j) ℂ :=
  fun b y => if y = Function.update z i b then 1 else 0

lemma conj_Vz_apply (i : Fin n) (z : (j : Fin n) → B j)
    (M : Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ) (b b' : B i) :
    conjMap (Vz i z) M b b' = M (Function.update z i b) (Function.update z i b') := by
  simp only [conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Vz, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, star_ite', star_one, star_zero,
    mul_ite, mul_one, mul_zero]

lemma ptraceExcept_eq_sum (i : Fin n) (b0 : B i) :
    ptraceExcept i = ∑ z ∈ Finset.univ.filter (fun z : (j : Fin n) → B j => z i = b0),
      conjMap (Vz i z) := by
  apply LinearMap.ext; intro M
  ext b b'
  rw [LinearMap.sum_apply, Matrix.sum_apply]
  simp only [conj_Vz_apply]
  change (∑ x : ((j : Fin n) → B j), if x i = b then M x (Function.update x i b') else 0) = _
  rw [Finset.sum_filter]
  rw [← (swapAt i b b0).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [swapAt, Equiv.coe_fn_mk, Function.update_self, Function.update_idem]
  by_cases hx : x i = b0
  · have h1 : Equiv.swap b b0 (x i) = b := by rw [hx]; exact Equiv.swap_apply_right b b0
    rw [if_pos h1, if_pos hx, h1]
  · have h1 : Equiv.swap b b0 (x i) ≠ b := by
      rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact hx
    rw [if_neg h1, if_neg hx]

lemma isChannel_marginal (Θ : Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ)
    (hΘ : IsChannel Θ) (i : Fin n) : IsChannel (marginal i Θ) := by
  have hne : Nonempty (B i) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hE : IsEmpty ((j : Fin n) → B j) := ⟨fun x => h.false (x i)⟩
    have h1 := hΘ.2 (1 : Matrix A A ℂ)
    rw [Matrix.trace_one] at h1
    have h2 : (Θ 1).trace = 0 := by simp [Matrix.trace]
    rw [h2] at h1
    have : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact this h1.symm
  obtain ⟨b0⟩ := hne
  refine ⟨?_, ?_⟩
  · unfold marginal
    rw [ptraceExcept_eq_sum i b0]
    exact isCP_comp _ _ (isCP_sum _ _ fun z _ => isCP_conj _) hΘ.1
  · intro ρ
    unfold marginal
    rw [LinearMap.comp_apply, ← hΘ.2 ρ]
    simp only [Matrix.trace, Matrix.diag]
    change (∑ b : B i, ∑ x : ((j : Fin n) → B j),
      if x i = b then (Θ ρ) x (Function.update x i b) else 0) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]
    simp

end Marg


section Joint
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- embedding of factor `i` next to the reference configuration `b0` -/
noncomputable def Wemb (b0 : (j : Fin n) → B j) (i : Fin n) : Matrix ((j : Fin n) → B j) (B i) ℂ :=
  fun x u => if x = Function.update b0 i u then 1 else 0

lemma sum_upd (b0 : (j : Fin n) → B j) (i : Fin n) (x : (j : Fin n) → B j) (g : B i → ℂ) :
    (∑ u, if x = Function.update b0 i u then g u else 0) =
      if x = Function.update b0 i (x i) then g (x i) else 0 := by
  rw [Finset.sum_eq_single (x i)]
  · intro u _ hu
    rw [if_neg]
    intro h; apply hu; rw [h]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma conjW_apply (b0 : (j : Fin n) → B j) (i : Fin n) (M : Matrix (B i) (B i) ℂ)
    (x y : (j : Fin n) → B j) :
    conjMap (Wemb b0 i) M x y = if x = Function.update b0 i (x i) then
      (if y = Function.update b0 i (y i) then M (x i) (y i) else 0) else 0 := by
  simp only [conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Wemb, ite_mul, one_mul,
    zero_mul, star_ite', star_one, star_zero, mul_ite, mul_one, mul_zero]
  have : ∀ u', (∑ u, if x = Function.update b0 i u then M u u' else 0) =
      if x = Function.update b0 i (x i) then M (x i) u' else 0 := fun u' => sum_upd b0 i x _
  simp only [this]
  rw [sum_upd b0 i y (fun u' => if x = Function.update b0 i (x i) then M (x i) u' else 0)]
  split_ifs <;> rfl

lemma sum_upd_all (b0 : (j : Fin n) → B j) (i : Fin n) (f : B i → ℂ) :
    (∑ x : (j : Fin n) → B j, if x = Function.update b0 i (x i) then f (x i) else 0) = ∑ u, f u := by
  have : ∀ x : (j : Fin n) → B j, (if x = Function.update b0 i (x i) then f (x i) else 0) =
      ∑ u, if x = Function.update b0 i u then f u else 0 := fun x => (sum_upd b0 i x f).symm
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq']
  simp

lemma ptrace_conjW_same (b0 : (j : Fin n) → B j) (l : Fin n) (M : Matrix (B l) (B l) ℂ) :
    ptraceExcept l (conjMap (Wemb b0 l) M) = M := by
  ext b b'
  change (∑ x : ((j : Fin n) → B j), if x l = b then
    conjMap (Wemb b0 l) M x (Function.update x l b') else 0) = _
  simp only [conjW_apply, Function.update_self]
  rw [Finset.sum_eq_single (Function.update b0 l b)]
  · simp
  · intro x _ hx
    by_cases h1 : x l = b
    · rw [if_pos h1, if_neg]
      intro h2; apply hx; rw [h2, h1]
    · rw [if_neg h1]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ptrace_conjW_other (b0 : (j : Fin n) → B j) (i l : Fin n) (hil : i ≠ l)
    (M : Matrix (B i) (B i) ℂ) :
    ptraceExcept l (conjMap (Wemb b0 i) M) = M.trace • Matrix.single (b0 l) (b0 l) (1 : ℂ) := by
  ext b b'
  change (∑ x : ((j : Fin n) → B j), if x l = b then
    conjMap (Wemb b0 i) M x (Function.update x l b') else 0) = _
  simp only [conjW_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  have hli : l ≠ i := Ne.symm hil
  have key : ∀ x : (j : Fin n) → B j, (if x l = b then (if x = Function.update b0 i (x i) then
      (if Function.update x l b' = Function.update b0 i ((Function.update x l b') i) then
        M (x i) ((Function.update x l b') i) else 0) else 0) else 0) =
      if b0 l = b ∧ b0 l = b' then
        (if x = Function.update b0 i (x i) then M (x i) (x i) else 0) else 0 := by
    intro x
    rw [Function.update_of_ne hil]
    by_cases hx : x = Function.update b0 i (x i)
    · have hxl : x l = b0 l := by rw [hx, Function.update_of_ne hli]
      by_cases hb : b0 l = b ∧ b0 l = b'
      · obtain ⟨h1, h2⟩ := hb
        have e : Function.update x l b' = x := by rw [← h2, ← hxl]; simp
        simp only [if_pos (show x l = b by rw [hxl, h1]), if_pos hx, e,
          if_pos (show b0 l = b ∧ b0 l = b' from ⟨h1, h2⟩)]
      · rw [if_neg hb]
        by_cases h1 : x l = b
        · rw [if_pos h1, if_pos hx, if_neg]
          intro h3
          apply hb
          refine ⟨by rw [← hxl, h1], ?_⟩
          have := congrFun h3 l
          rw [Function.update_self, Function.update_of_ne hli] at this
          exact this.symm
        · rw [if_neg h1]
    · rw [if_neg hx]
      split_ifs <;> rfl
  simp only [key]
  by_cases hb : b0 l = b ∧ b0 l = b'
  · simp only [if_pos hb]
    rw [sum_upd_all b0 i (fun u => M u u)]
    simp [Matrix.trace]
  · simp only [if_neg hb, Finset.sum_const_zero]

end Joint


section Joint2
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- replacement channel onto the basis state `c` -/
noncomputable def repl {C : Type} [Fintype C] [DecidableEq C] (c : C) :
    Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ :=
  ∑ a, conjMap (Matrix.single c a (1 : ℂ))

lemma repl_apply {C : Type} [Fintype C] [DecidableEq C] (c : C) (ρ : Matrix A A ℂ) :
    repl c ρ = ρ.trace • Matrix.single c c (1 : ℂ) := by
  rw [repl, LinearMap.sum_apply]
  ext x y
  rw [Matrix.sum_apply]
  simp only [conjMap_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag]
  by_cases hx : c = x
  · by_cases hy : c = y
    · subst hx; subst hy; simp
    · simp [hy]
  · simp [hx]

lemma isChannel_repl {C : Type} [Fintype C] [DecidableEq C] (c : C) :
    IsChannel (repl (A := A) c) := by
  refine ⟨isCP_sum _ _ (fun a _ => isCP_conj _), fun ρ => ?_⟩
  rw [repl_apply, Matrix.trace_smul]
  simp [Matrix.trace, Matrix.single_apply]

lemma ptrace_repl (b0 : (j : Fin n) → B j) (l : Fin n) (ρ : Matrix A A ℂ) :
    ptraceExcept l (repl b0 ρ) = repl (b0 l) ρ := by
  rw [repl_apply, repl_apply]
  ext b b'
  change (∑ x : ((j : Fin n) → B j), if x l = b then
    (ρ.trace • Matrix.single b0 b0 (1 : ℂ)) x (Function.update x l b') else 0) = _
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single b0]
  · by_cases h1 : b0 l = b
    · rw [if_pos h1]
      by_cases h2 : b0 l = b'
      · rw [if_pos ⟨rfl, by rw [← h2]; simp⟩, if_pos ⟨h1, h2⟩]
      · rw [if_neg, if_neg]
        · intro h; exact h2 h.2
        · intro h; apply h2; have := congrFun h.2 l; rw [Function.update_self] at this; exact this
    · rw [if_neg h1, if_neg]; intro h; exact h1 h.1
  · intro x _ hx
    split_ifs with h1 h2
    · exact absurd h2.1.symm hx
    · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Wemb_isometry (b0 : (j : Fin n) → B j) (i : Fin n) :
    (Wemb b0 i)ᴴ * Wemb b0 i = 1 := by
  ext u u'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Wemb, star_ite', star_one, star_zero,
    mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero, Matrix.one_apply]
  rw [Finset.sum_eq_single (Function.update b0 i u)]
  · simp only [if_true]
    by_cases h : u = u'
    · subst h; simp
    · rw [if_neg, if_neg h]
      intro h2; apply h
      have := congrFun h2 i
      simpa using this
  · intro x _ hx; rw [if_neg hx]; split_ifs <;> rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the joint channel `(1/(n+1)) (Σ_i Λ_i ⊗ |b0⟩⟨b0|_{-i} + |b0⟩⟨b0| Tr)` -/
noncomputable def Theta0 (b0 : (j : Fin n) → B j)
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) :
    Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ :=
  ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • (∑ i, (conjMap (Wemb b0 i)).comp (Λ i) + repl b0)

lemma isChannel_Theta0 (b0 : (j : Fin n) → B j)
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) (hΛ : ∀ i, IsChannel (Λ i)) :
    IsChannel (Theta0 b0 Λ) := by
  refine ⟨?_, ?_⟩
  · unfold Theta0
    apply isCP_smul _ (by positivity)
    exact isCP_add _ _ (isCP_sum _ _ fun i _ => isCP_comp _ _ (isCP_conj _) (hΛ i).1)
      (isChannel_repl b0).1
  · intro ρ
    unfold Theta0
    rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_sum, (isChannel_repl b0).2 ρ]
    have h : ∀ i, (((conjMap (Wemb b0 i)).comp (Λ i)) ρ).trace = ρ.trace := by
      intro i
      rw [LinearMap.comp_apply, conjMap_apply, Matrix.trace_mul_cycle,
        Wemb_isometry, Matrix.one_mul, (hΛ i).2 ρ]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [nsmul_eq_mul]
    push_cast
    field_simp

lemma marginal_Theta0 (b0 : (j : Fin n) → B j)
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) (hΛ : ∀ i, IsChannel (Λ i))
    (l : Fin n) :
    marginal l (Theta0 b0 Λ) =
      ((1 + (((n : ℝ)) : ℂ))⁻¹) • (Λ l + (((n : ℝ)) : ℂ) • repl (b0 l)) := by
  apply LinearMap.ext; intro ρ
  unfold marginal Theta0
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
    map_smul, map_add, map_sum]
  simp only [LinearMap.comp_apply]
  rw [ptrace_repl, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), ptrace_conjW_same]
  have h : ∀ i ∈ Finset.univ.erase l,
      ptraceExcept l (conjMap (Wemb b0 i) (Λ i ρ)) = repl (b0 l) ρ := by
    intro i hi
    rw [ptrace_conjW_other b0 i l (Finset.ne_of_mem_erase hi), (hΛ i).2 ρ, ← repl_apply]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l),
    Finset.card_univ, Fintype.card_fin]
  rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply]
  have hn : 1 ≤ n := by have := l.2; omega
  have e1 : (n - 1) • repl (b0 l) ρ + repl (b0 l) ρ = (((n : ℝ)) : ℂ) • repl (A := A) (b0 l) ρ := by
    rw [← succ_nsmul, Nat.sub_add_cancel hn, ← Nat.cast_smul_eq_nsmul ℂ]
    simp
  rw [add_assoc, e1]
  congr 1
  push_cast
  rw [one_div, add_comm]

end Joint2


end T1W

lemma nonempty_of_channel' {A C : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype C]
    [DecidableEq C] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ) (hΦ : IsChannel Φ) : Nonempty C := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := hΦ.2 (1 : Matrix A A ℂ)
  rw [Matrix.trace_one] at h1
  have h2 : (Φ 1).trace = 0 := by simp [Matrix.trace]
  rw [h2] at h1
  have : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact this h1.symm

lemma measChannel_eq {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (K : X → Matrix A A ℂ) (ρ : Matrix A A ℂ) :
    measChannel K ρ = ∑ x, (K x * ρ).trace • Matrix.single x x (1 : ℂ) := by
  unfold measChannel
  rw [LinearMap.sum_apply]
  rfl

open T1W in
/-- arXiv:2605.11924v3, **Theorem 3** (information-error-disturbance tradeoff). -/
theorem solution {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] (hd : 2 ≤ Fintype.card A)
    (E K : X → Matrix A A ℂ) (hE : IsPOVM E) (hK : IsPOVM K)
    (Λ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ) (hΛK : ChannelPOVMCompatible Λ K) :
    2 * (Real.sqrt (robMeas E + 1) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1) ≤
      povmError E K + disturbance Λ := by
  classical
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a0⟩ := (inferInstance : Nonempty A)
  have hid : IsChannel (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) := by
    refine ⟨fun k Y hY => ?_, fun ρ => rfl⟩
    have : ampliate (Fin k) (⇑(LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)) Y = Y := by
      ext p q; simp [ampliate]
    rw [this]; exact hY
  have hmE : IsChannel (measChannel E) := isChannel_measChannel E hE
  have hmK : IsChannel (measChannel K) := isChannel_measChannel K hK
  have h4 := IncompatRoI.proposition_4 hd E hE
  have hred := (IncompatRoI.roi_reduction LinearMap.id hid E hE E hE).1
  have hfam : ∀ i, IsChannel (pairFam (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)
      (measChannel E) i) := by
    intro i; fin_cases i
    · exact hid
    · exact hmE
  have h1 := (IncompatRoI.theorem_1 (pairFam (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)
      (measChannel E)) hfam).1
  obtain ⟨I, hIcp, hItp, hIsum, hItr⟩ := hΛK
  have key : ∀ R : Matrix B B ℂ →ₗ[ℂ] Matrix A A ℂ, IsChannel R →
      minTotalError (pairFam (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) (measChannel E)) ≤
        povmError E K + diamondNorm (R.comp Λ - LinearMap.id) := by
    intro R hR
    let J : X → (Matrix A A ℂ →ₗ[ℂ] Matrix (![A, X] 0) (![A, X] 0) ℂ) := fun x =>
      pairFam (R.comp (I x)) (0 : Matrix A A ℂ →ₗ[ℂ] Matrix X X ℂ) 0
    let Θ : Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin 2) → ![A, X] j) ((j : Fin 2) → ![A, X] j) ℂ :=
      ∑ x, (conjMap (Wemb (n := 2) (B := ![A, X]) (pj a0 x) 0)).comp (J x)
    have hJcp : ∀ x, IsCP (J x) := fun x => isCP_comp _ _ hR.1 (hIcp x)
    have hJtr : ∀ x ρ, (J x ρ).trace = (K x * ρ).trace := by
      intro x ρ
      show (R (I x ρ)).trace = _
      rw [hR.2, hItr]
    have hΘ : IsChannel Θ := by
      refine ⟨isCP_sum _ _ fun x _ => isCP_comp _ _ (isCP_conj _) (hJcp x), ?_⟩
      intro ρ
      simp only [Θ, LinearMap.sum_apply, LinearMap.comp_apply, conjMap_apply, Matrix.trace_sum]
      have h : ∀ x, (Wemb (n := 2) (B := ![A, X]) (pj a0 x) 0 * J x ρ *
          (Wemb (n := 2) (B := ![A, X]) (pj a0 x) 0)ᴴ).trace = (I x ρ).trace := by
        intro x
        rw [Matrix.trace_mul_cycle, Wemb_isometry, Matrix.one_mul]
        exact hR.2 _
      simp only [h]
      rw [← Matrix.trace_sum, ← LinearMap.sum_apply]
      exact hItp ρ
    have hm0 : marginal 0 Θ = pairFam (R.comp Λ) (measChannel K) 0 := by
      apply LinearMap.ext; intro ρ
      unfold marginal
      simp only [Θ, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, ptrace_conjW_same]
      show ∑ x, R (I x ρ) = R (Λ ρ)
      rw [← map_sum, ← LinearMap.sum_apply, hIsum]
    have hm1 : marginal 1 Θ = pairFam (R.comp Λ) (measChannel K) 1 := by
      apply LinearMap.ext; intro ρ
      unfold marginal
      simp only [Θ, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      rw [Finset.sum_congr rfl (fun x _ => ptrace_conjW_other (pj a0 x) 0 1 (by decide) (J x ρ))]
      show _ = measChannel K ρ
      rw [measChannel_eq]
      simp only [hJtr]
      rfl
    have hT0 : ∀ e ∈ {e : ℝ | ∃ Θ' : Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin 2) → ![A, X] j)
        ((j : Fin 2) → ![A, X] j) ℂ, IsChannel Θ' ∧
        e = ∑ i, diamondNorm (pairFam (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)
          (measChannel E) i - marginal i Θ')}, 0 ≤ e := by
      rintro e ⟨Θ', _, rfl⟩
      exact Finset.sum_nonneg fun i _ => diamond_nonneg _
    have hle := csInf_le ⟨0, hT0⟩ ⟨Θ, hΘ, rfl⟩
    rw [Fin.sum_univ_two, hm0, hm1] at hle
    have e0 : diamondNorm (pairFam (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)
        (measChannel E) 0 - pairFam (R.comp Λ) (measChannel K) 0) =
        diamondNorm ((LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) - R.comp Λ) := rfl
    have e1 : diamondNorm (pairFam (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)
        (measChannel E) 1 - pairFam (R.comp Λ) (measChannel K) 1) =
        diamondNorm (measChannel E - measChannel K) := rfl
    rw [e0, e1] at hle
    have hneg : diamondNorm ((LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) - R.comp Λ) =
        diamondNorm (R.comp Λ - LinearMap.id) := by
      rw [← neg_sub]; exact diamond_neg _
    have hE1 := IncompatRoI.eq_E1_bound E K hE hK
    have hpe : povmError E K = ∑ x, opNorm (E x - K x) := rfl
    change _ ≤ _ at hle
    unfold minTotalError
    linarith
  have hL : ∀ R : Matrix B B ℂ →ₗ[ℂ] Matrix A A ℂ, IsChannel R →
      2 * (Real.sqrt (robMeas E + 1) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1) - povmError E K ≤
        diamondNorm (R.comp Λ - LinearMap.id) := by
    intro R hR
    have hk := key R hR
    rw [hred] at h4
    rw [mul_div_assoc]
    linarith
  haveI : Nonempty B := nonempty_of_channel' Λ hΛ
  unfold disturbance
  have hne : {e : ℝ | ∃ R : Matrix B B ℂ →ₗ[ℂ] Matrix A A ℂ, IsChannel R ∧
      e = diamondNorm (R.comp Λ - LinearMap.id)}.Nonempty :=
    ⟨_, repl (A := B) a0, isChannel_repl a0, rfl⟩
  have := le_csInf hne (fun e he => by
    obtain ⟨R, hR, rfl⟩ := he
    exact hL R hR)
  linarith
