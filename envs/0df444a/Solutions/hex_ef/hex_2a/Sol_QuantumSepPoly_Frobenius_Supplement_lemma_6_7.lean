-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.Supplement.lemma_6_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:04:20.806972+00:00
-- url     : https://prove2.me/submissions/dd27ee13-5d06-406a-b4e8-625908ff7896

import Definitions.hex_49.hex_37.Def_QuantumSepPoly_Frobenius_Supplement_IdealState
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open scoped BigOperators ENNReal

namespace A8L67

open QuantumSepPoly.Frobenius QuantumSepPoly.Frobenius.Supplement

/-- The quadratic form `⟨ψ, M ψ⟩`. -/
noncomputable def qf {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, star (ψ i) * M i j * ψ j

lemma trace_mul_pure {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    (M * pure ψ).trace = qf M ψ := by
  unfold qf Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show QuantumSepPoly.Frobenius.pure ψ j i = ψ j * star (ψ i) from rfl]
  ring

lemma qf_add {ι : Type*} [Fintype ι] (M M' : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    qf (M + M') ψ = qf M ψ + qf M' ψ := by
  unfold qf
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma qf_smul {ι : Type*} [Fintype ι] (c : ℂ) (M : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    qf (c • M) ψ = c * qf M ψ := by
  unfold qf
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma qf_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    qf M ψ = ∑ i, star (ψ i) * (M.mulVec ψ) i := by
  unfold qf Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma sum_sum_prod {R : Type*} [Fintype R] (k : ℕ) (h : Fin k → R → R → ℂ) :
    ∑ x : Fin k → R, ∑ y : Fin k → R, ∏ l, h l (x l) (y l) = ∏ l, ∑ a, ∑ b, h l a b := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.prod_sum]

section V

variable {N A : ℕ} (z : Fin N → Fin A)

lemma v_apply (r : Register N A) :
    assignmentVector z r = if r.2 = z r.1 then ((Real.sqrt N : ℝ) : ℂ)⁻¹ else 0 := by
  unfold assignmentVector
  split_ifs <;> simp

lemma v_star (r : Register N A) : star (assignmentVector z r) = assignmentVector z r := by
  rw [v_apply]
  split_ifs <;> simp

lemma v_row (i : Fin N) : ∑ α, assignmentVector z (i, α) = ((Real.sqrt N : ℝ) : ℂ)⁻¹ := by
  simp only [v_apply]
  rw [Finset.sum_ite_eq']
  simp

lemma v_sum (hN : 1 ≤ N) : ∑ r, assignmentVector z r = ((Real.sqrt N : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]
  simp only [v_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs : (Real.sqrt N : ℝ) ≠ 0 := by positivity
  have h2 : (Real.sqrt N : ℝ) * Real.sqrt N = N := Real.mul_self_sqrt (by positivity)
  have h2c : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, h2]
    simp
  rw [← h2c]
  field_simp

lemma v_sq_row (i : Fin N) :
    ∑ α, star (assignmentVector z (i, α)) * assignmentVector z (i, α) = ((N : ℝ) : ℂ)⁻¹ := by
  simp only [v_star]
  simp only [v_apply, mul_ite, ite_mul, mul_zero, zero_mul, if_true]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, ← mul_inv]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]

lemma v_norm (hN : 1 ≤ N) : ∑ r, star (assignmentVector z r) * assignmentVector z r = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [v_sq_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  push_cast
  field_simp

end V

/-- The product state `v_z^{⊗k}`. -/
noncomputable def phi {N A : ℕ} (z : Fin N → Fin A) (k : ℕ) : Block N A k → ℂ :=
  fun x => ∏ l, assignmentVector z (x l)

lemma phi_norm {N A : ℕ} (z : Fin N → Fin A) (k : ℕ) (hN : 1 ≤ N) :
    ∑ x, star (phi z k x) * phi z k x = 1 := by
  unfold phi
  have : ∀ x : Block N A k, star (∏ l, assignmentVector z (x l)) * ∏ l, assignmentVector z (x l) =
      ∏ l, (star (assignmentVector z (x l)) * assignmentVector z (x l)) := by
    intro x
    rw [Finset.prod_mul_distrib, star_prod]
  simp only [this]
  rw [← Fintype.prod_sum (fun (l : Fin k) (r : Register N A) =>
    star (assignmentVector z r) * assignmentVector z r)]
  simp only [v_norm z hN, Finset.prod_const_one]

/-- The two-block ideal vector `v_z^{⊗k} ⊗ v_z^{⊗k}`. -/
noncomputable def Psi {N A : ℕ} (z : Fin N → Fin A) (k : ℕ) : Block N A k × Block N A k → ℂ :=
  fun x => phi z k x.1 * phi z k x.2

lemma Psi_norm {N A : ℕ} (z : Fin N → Fin A) (k : ℕ) (hN : 1 ≤ N) :
    ∑ x, star (Psi z k x) * Psi z k x = 1 := by
  unfold Psi
  rw [Fintype.sum_prod_type]
  have : ∀ a b : Block N A k, star (phi z k a * phi z k b) * (phi z k a * phi z k b) =
      (star (phi z k a) * phi z k a) * (star (phi z k b) * phi z k b) := by
    intro a b
    rw [star_mul']
    ring
  simp only [this, ← Finset.mul_sum, ← Finset.sum_mul, phi_norm z k hN, one_mul]

lemma phi_update {N A : ℕ} (z : Fin N → Fin A) (k : ℕ) (a b : Block N A k) (l : Fin k) :
    phi z k (Function.update a l (b l)) * phi z k (Function.update b l (a l)) =
      phi z k a * phi z k b := by
  unfold phi
  rw [Fintype.prod_eq_mul_prod_compl l, Fintype.prod_eq_mul_prod_compl l
    (f := fun j => assignmentVector z (Function.update b l (a l) j)),
    Fintype.prod_eq_mul_prod_compl l (f := fun j => assignmentVector z (a j)),
    Fintype.prod_eq_mul_prod_compl l (f := fun j => assignmentVector z (b j))]
  have h1 : ∏ j ∈ ({l}ᶜ : Finset (Fin k)), assignmentVector z (Function.update a l (b l) j) =
      ∏ j ∈ ({l}ᶜ : Finset (Fin k)), assignmentVector z (a j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (by simpa using hj)]
  have h2 : ∏ j ∈ ({l}ᶜ : Finset (Fin k)), assignmentVector z (Function.update b l (a l) j) =
      ∏ j ∈ ({l}ᶜ : Finset (Fin k)), assignmentVector z (b j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (by simpa using hj)]
  simp only [Function.update_self]
  rw [h1, h2]
  ring

lemma swap_fix {N A : ℕ} (z : Fin N → Fin A) (k : ℕ) (l : Fin k) :
    (swapMatrix N A k l).mulVec (Psi z k) = Psi z k := by
  funext x
  set σ : Block N A k × Block N A k → Block N A k × Block N A k :=
    fun y => (Function.update y.1 l (y.2 l), Function.update y.2 l (y.1 l)) with hσ
  have hinv : ∀ y, σ (σ y) = y := by
    intro y
    simp only [hσ, Function.update_self, Function.update_idem, Function.update_eq_self]
  have hiff : ∀ y, σ y = x ↔ y = σ x := by
    intro y
    constructor
    · intro h; rw [← h, hinv]
    · intro h; rw [h, hinv]
  simp only [Matrix.mulVec, dotProduct, swapMatrix]
  have : ∀ y, (if (Function.update y.1 l (y.2 l), Function.update y.2 l (y.1 l)) = x then (1 : ℂ)
      else 0) * Psi z k y = if y = σ x then Psi z k y else 0 := by
    intro y
    have := hiff y
    simp only [hσ] at this
    by_cases h : y = σ x
    · rw [if_pos (this.mpr h), if_pos h, one_mul]
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h, zero_mul]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold Psi
  simp only [hσ]
  exact phi_update z k x.1 x.2 l

lemma list_prod_fix {ι : Type*} [Fintype ι] [DecidableEq ι] (L : List (Matrix ι ι ℂ)) (ψ : ι → ℂ)
    (h : ∀ M ∈ L, M.mulVec ψ = ψ) : L.prod.mulVec ψ = ψ := by
  induction L with
  | nil => simp
  | cons M L ih =>
    rw [List.prod_cons, ← Matrix.mulVec_mulVec, ih (fun M' hM' => h M' (List.mem_cons_of_mem _ hM')),
      h M List.mem_cons_self]

lemma swaps_fix {N A : ℕ} (z : Fin N → Fin A) (k : ℕ) :
    (List.ofFn (fun l : Fin k => (1/2 : ℂ) • (1 + swapMatrix N A k l))).prod.mulVec (Psi z k) =
      Psi z k := by
  apply list_prod_fix
  intro M hM
  rw [List.mem_ofFn] at hM
  obtain ⟨l, rfl⟩ := hM
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, swap_fix]
  funext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

lemma qf_G {N A : ℕ} (z : Fin N → Fin A) (k : ℕ) (hN : 1 ≤ N) (C : BlockOp N A k)
    (G : Matrix (Block N A k × Block N A k) (Block N A k × Block N A k) ℂ)
    (hG : G = fun x y : Block N A k × Block N A k =>
      C x.1 y.1 * (if x.2 = y.2 then 1 else 0) + (if x.1 = y.1 then 1 else 0) * C x.2 y.2) :
    qf G (Psi z k) = 2 * qf C (phi z k) := by
  have hGv : G.mulVec (Psi z k) = fun x => (C.mulVec (phi z k)) x.1 * phi z k x.2 +
        phi z k x.1 * (C.mulVec (phi z k)) x.2 := by
    funext x
    rw [hG]
    simp only [Matrix.mulVec, dotProduct, Psi, Fintype.sum_prod_type, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      ring
    · rw [Finset.sum_eq_single x.1 (fun b _ hb => by
        apply Finset.sum_eq_zero
        intro c _
        simp [Ne.symm hb]) (by simp)]
      simp only [if_true, one_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
  rw [qf_mulVec G (Psi z k), hGv, qf_mulVec C (phi z k)]
  simp only [Psi, Fintype.sum_prod_type]
  have hn := phi_norm z k hN
  have e : ∀ a b : Block N A k, star (phi z k a * phi z k b) *
      ((C.mulVec (phi z k)) a * phi z k b + phi z k a * (C.mulVec (phi z k)) b) =
      (star (phi z k a) * (C.mulVec (phi z k)) a) * (star (phi z k b) * phi z k b) +
      (star (phi z k a) * phi z k a) * (star (phi z k b) * (C.mulVec (phi z k)) b) := by
    intro a b
    rw [star_mul']
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hn, mul_one, one_mul]
  ring

lemma edge_one {N A : ℕ} (I : MaxCSP N 2 (Fin A)) (δ : ℕ) (hI : Sparse I δ)
    (z : Fin N → Fin A) (hz : cspValue I z = 1) (i j : Fin N) :
    edgePredicate I i j (z i) (z j) = 1 := by
  -- every constraint is satisfied
  have hall : ∀ t ∈ I.constraints, I.predicate t (fun idx => z (t idx)) = 1 := by
    have hcard : (0 : ℝ) < I.constraints.card := by exact_mod_cast I.nonempty.card_pos
    unfold cspValue at hz
    rw [div_eq_one_iff_eq hcard.ne'] at hz
    have h01 : ∀ t ∈ I.constraints, I.predicate t (fun idx => z (t idx)) ≤ 1 := by
      intro t ht
      rcases hI.2.1 t ht (fun idx => z (t idx)) with h | h <;> rw [h] <;> norm_num
    have hsum : ∑ t ∈ I.constraints, (1 - I.predicate t (fun idx => z (t idx))) = 0 := by
      rw [Finset.sum_sub_distrib, hz]
      simp
    intro t ht
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun t ht => sub_nonneg.mpr (h01 t ht))).mp hsum t ht
    linarith
  unfold edgePredicate
  split_ifs with h1 h2
  · have hs := Classical.choose_spec h1
    rw [show (![z i, z j] : Fin 2 → Fin A) = fun idx => z (Classical.choose h1 idx) by
      funext idx
      fin_cases idx
      · simp [hs.2.1]
      · simp [hs.2.2]]
    exact hall _ hs.1
  · have hs := Classical.choose_spec h2
    rw [show (![z j, z i] : Fin 2 → Fin A) = fun idx => z (Classical.choose h2 idx) by
      funext idx
      fin_cases idx
      · simp [hs.2.1]
      · simp [hs.2.2]]
    exact hall _ hs.1
  · rfl

lemma qf_consistency {N A : ℕ} (I : MaxCSP N 2 (Fin A)) (k : ℕ) (hN : 1 ≤ N)
    (z : Fin N → Fin A) (hz : ∀ i j, edgePredicate I i j (z i) (z j) = 1) :
    qf (consistency I k) (phi z k) = 1 := by
  have hoff : ∀ x y : Block N A k, x ≠ y → consistency I k x y = 0 := by
    intro x y h
    unfold consistency
    rw [if_neg h]
  have hcx : ∀ x : Block N A k, phi z k x ≠ 0 → consistency I k x x = 1 := by
    intro x h0
    have hx : ∀ l, (x l).2 = z (x l).1 := by
      intro l
      have := (Finset.prod_ne_zero_iff.mp h0) l (Finset.mem_univ _)
      rw [v_apply] at this
      by_contra hne
      exact this (if_neg hne)
    have hc : (∏ l : Fin k, ∏ r : Fin k,
        (if (x l).1 = (x r).1 then (if (x l).2 = (x r).2 then 1 else 0) else 1) *
        edgePredicate I (x l).1 (x r).1 (x l).2 (x r).2 : ℝ) = 1 := by
      apply Finset.prod_eq_one
      intro l _
      apply Finset.prod_eq_one
      intro r _
      rw [hx l, hx r, hz]
      split_ifs with h1 h2
      · ring
      · exact absurd (by rw [h1]) h2
      · ring
    unfold consistency
    rw [if_pos rfl, hc]
    simp
  unfold qf
  rw [← phi_norm z k hN]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single x (fun y _ hy => by rw [hoff x y (Ne.symm hy)]; ring) (by simp)]
  by_cases h0 : phi z k x = 0
  · rw [h0]; ring
  · rw [hcx x h0]; ring

lemma v_star_sum {N A : ℕ} (z : Fin N → Fin A) (hN : 1 ≤ N) :
    ∑ r, star (assignmentVector z r) = ((Real.sqrt N : ℝ) : ℂ) := by
  simp only [v_star]
  exact v_sum z hN

lemma unif_site_in {N A : ℕ} (z : Fin N → Fin A) (hN : 1 ≤ N) (hA : 1 ≤ A) :
    ∑ a : Register N A, ∑ b : Register N A,
      star (assignmentVector z a) * (1 / ((N : ℂ) * A)) * assignmentVector z b = 1 / (A : ℂ) := by
  have e : ∀ a : Register N A, ∑ b : Register N A,
      star (assignmentVector z a) * (1 / ((N : ℂ) * A)) * assignmentVector z b =
      star (assignmentVector z a) * (1 / ((N : ℂ) * A)) * ((Real.sqrt N : ℝ) : ℂ) := by
    intro a
    rw [← Finset.mul_sum, v_sum z hN]
  simp only [e]
  rw [← Finset.sum_mul, ← Finset.sum_mul, v_star_sum z hN]
  have h2 : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast (show A ≠ 0 by omega)
  calc ((Real.sqrt N : ℝ) : ℂ) * (1 / ((N : ℂ) * A)) * ((Real.sqrt N : ℝ) : ℂ)
      = (((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ)) / ((N : ℂ) * A) := by ring
    _ = _ := by rw [h2]; field_simp

lemma unif_site_out {N A : ℕ} (z : Fin N → Fin A) (hN : 1 ≤ N) (hA : 1 ≤ A) :
    ∑ a : Register N A, ∑ b : Register N A,
      star (assignmentVector z a) *
        (if a.1 = b.1 then (if a.2 = b.2 then 1 else 0) - 1 / (A : ℂ) else 0) *
        assignmentVector z b = 1 - 1 / (A : ℂ) := by
  rw [Fintype.sum_prod_type]
  have e1 : ∀ i : Fin N, ∀ α : Fin A, ∑ b : Register N A,
      star (assignmentVector z (i, α)) *
        (if (i, α).1 = b.1 then (if (i, α).2 = b.2 then 1 else 0) - 1 / (A : ℂ) else 0) *
        assignmentVector z b =
      ∑ β : Fin A, star (assignmentVector z (i, α)) *
        ((if α = β then 1 else 0) - 1 / (A : ℂ)) * assignmentVector z (i, β) := by
    intro i α
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i (fun j _ hj => by
      apply Finset.sum_eq_zero
      intro β _
      simp [Ne.symm hj]) (by simp)]
    simp
  simp only [e1]
  have e2 : ∀ i : Fin N, ∑ α : Fin A, ∑ β : Fin A, star (assignmentVector z (i, α)) *
      ((if α = β then 1 else 0) - 1 / (A : ℂ)) * assignmentVector z (i, β) =
      ((N : ℝ) : ℂ)⁻¹ - 1 / (A : ℂ) * ((N : ℝ) : ℂ)⁻¹ := by
    intro i
    have h1 : ∑ α : Fin A, ∑ β : Fin A, star (assignmentVector z (i, α)) *
        ((if α = β then 1 else 0) - 1 / (A : ℂ)) * assignmentVector z (i, β) =
        ∑ α : Fin A, star (assignmentVector z (i, α)) * assignmentVector z (i, α) -
          1 / (A : ℂ) * ((∑ α : Fin A, star (assignmentVector z (i, α))) *
            (∑ β : Fin A, assignmentVector z (i, β))) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro α _
      rw [Finset.mul_sum]
      have : star (assignmentVector z (i, α)) * assignmentVector z (i, α) =
          ∑ β : Fin A, star (assignmentVector z (i, α)) * (if α = β then 1 else 0) *
            assignmentVector z (i, β) := by
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq]
        simp
      rw [this, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro β _
      ring
    rw [h1, v_sq_row]
    simp only [v_star, v_row]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  push_cast
  field_simp

lemma prod_ite_mem_pow {k : ℕ} (S : Finset (Fin k)) (p q : ℂ) :
    ∏ l : Fin k, (if l ∈ S then p else q) = p ^ S.card * q ^ (k - S.card) := by
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  · congr 1
    ext l
    simp
  · have : (Finset.univ.filter fun l : Fin k => ¬ l ∈ S) = Sᶜ := by ext l; simp
    rw [this, Finset.card_compl, Fintype.card_fin]

lemma qf_uniformity {N A : ℕ} (z : Fin N → Fin A) (k : ℕ) (hN : 1 ≤ N) (hA : 1 ≤ A) :
    qf (QuantumSepPoly.Frobenius.Supplement.uniformity N A k) (phi z k) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun S => Nat.ceil ((k : ℝ) / (4 * A)) ≤ S.card),
        (1 / (A : ℂ)) ^ S.card * (1 - 1 / (A : ℂ)) ^ (k - S.card) := by
  unfold qf QuantumSepPoly.Frobenius.Supplement.uniformity phi
  have e : ∀ x y : Block N A k, star (∏ l, assignmentVector z (x l)) *
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun S => Nat.ceil ((k : ℝ) / (4 * A)) ≤ S.card),
        ∏ l : Fin k, if l ∈ S then (1 / ((N : ℂ) * A)) else
          (if (x l).1 = (y l).1 then
            (if (x l).2 = (y l).2 then 1 else 0) - 1 / (A : ℂ) else 0)) *
      ∏ l, assignmentVector z (y l) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun S => Nat.ceil ((k : ℝ) / (4 * A)) ≤ S.card),
        ∏ l : Fin k, (star (assignmentVector z (x l)) *
          (if l ∈ S then (1 / ((N : ℂ) * A)) else
            (if (x l).1 = (y l).1 then
              (if (x l).2 = (y l).2 then 1 else 0) - 1 / (A : ℂ) else 0)) *
          assignmentVector z (y l)) := by
    intro x y
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    rw [star_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [e]
  have hc : ∀ x : Block N A k, ∑ y : Block N A k,
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun S => Nat.ceil ((k : ℝ) / (4 * A)) ≤ S.card),
        ∏ l : Fin k, (star (assignmentVector z (x l)) *
          (if l ∈ S then (1 / ((N : ℂ) * A)) else
            (if (x l).1 = (y l).1 then
              (if (x l).2 = (y l).2 then 1 else 0) - 1 / (A : ℂ) else 0)) *
          assignmentVector z (y l)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun S => Nat.ceil ((k : ℝ) / (4 * A)) ≤ S.card),
        ∑ y : Block N A k, ∏ l : Fin k, (star (assignmentVector z (x l)) *
          (if l ∈ S then (1 / ((N : ℂ) * A)) else
            (if (x l).1 = (y l).1 then
              (if (x l).2 = (y l).2 then 1 else 0) - 1 / (A : ℂ) else 0)) *
          assignmentVector z (y l)) := fun x => Finset.sum_comm
  simp only [hc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [sum_sum_prod k (fun l a b => star (assignmentVector z a) *
    (if l ∈ S then (1 / ((N : ℂ) * A)) else
      (if a.1 = b.1 then (if a.2 = b.2 then 1 else 0) - 1 / (A : ℂ) else 0)) *
    assignmentVector z b)]
  rw [← prod_ite_mem_pow]
  apply Finset.prod_congr rfl
  intro l _
  by_cases hl : l ∈ S
  · simp only [hl, if_true]
    exact unif_site_in z hN hA
  · simp only [hl, if_false]
    exact unif_site_out z hN hA

lemma tail_bound (k A : ℕ) (hA : 1 ≤ A) (ε : ℝ) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hk : 4 * (A : ℝ) * Real.logb 2 (1 / ε) ≤ k) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun S => ¬ (Nat.ceil ((k : ℝ) / (4 * A)) ≤ S.card)),
      (1 / (A : ℝ)) ^ S.card * (1 - 1 / (A : ℝ)) ^ (k - S.card) ≤ ε := by
  set p : ℝ := 1 / (A : ℝ) with hp
  clear_value p
  set m₀ : ℕ := Nat.ceil ((k : ℝ) / (4 * A)) with hm₀
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hA0]
    exact_mod_cast hA
  -- termwise domination
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter
      (fun S => ¬ (m₀ ≤ S.card)),
      p ^ S.card * (1 - p) ^ (k - S.card) ≤ (4 : ℝ) ^ m₀ * ((p / 4) ^ S.card * (1 - p) ^ (k - S.card)) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
    have h4 : (4 : ℝ) ^ S.card ≤ (4 : ℝ) ^ m₀ := pow_le_pow_right₀ (by norm_num) hS.le
    have hq : 0 ≤ p ^ S.card * (1 - p) ^ (k - S.card) := by
      apply mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg (by linarith) _)
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ S.card := by positivity
    calc p ^ S.card * (1 - p) ^ (k - S.card)
        = (4 : ℝ) ^ S.card * ((p / 4) ^ S.card * (1 - p) ^ (k - S.card)) := by
          rw [div_pow]
          field_simp
      _ ≤ (4 : ℝ) ^ m₀ * ((p / 4) ^ S.card * (1 - p) ^ (k - S.card)) := by
          apply mul_le_mul_of_nonneg_right h4
          apply mul_nonneg (pow_nonneg (div_nonneg hp0.le (by norm_num)) _) (pow_nonneg (by linarith) _)
  calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => ¬ (m₀ ≤ S.card)),
        p ^ S.card * (1 - p) ^ (k - S.card)
      ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => ¬ (m₀ ≤ S.card)),
        (4 : ℝ) ^ m₀ * ((p / 4) ^ S.card * (1 - p) ^ (k - S.card)) := Finset.sum_le_sum hterm
    _ ≤ ∑ S : Finset (Fin k), (4 : ℝ) ^ m₀ * ((p / 4) ^ S.card * (1 - p) ^ (k - S.card)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro S _ _
        apply mul_nonneg (by positivity)
        apply mul_nonneg (pow_nonneg (div_nonneg hp0.le (by norm_num)) _) (pow_nonneg (by linarith) _)
    _ = (4 : ℝ) ^ m₀ * (1 - 3 * p / 4) ^ k := by
        rw [← Finset.mul_sum, Fin.sum_pow_mul_eq_add_pow]
        congr 2
        ring
    _ ≤ ε := by
        have hL := Real.log_two_lt_d9
        have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hb : 0 ≤ 1 - 3 * p / 4 := by linarith
        have h1 : (1 - 3 * p / 4) ^ k ≤ Real.exp (k * (-(3 * p / 4))) := by
          rw [Real.exp_nat_mul]
          apply pow_le_pow_left₀ hb
          have := Real.add_one_le_exp (-(3 * p / 4))
          linarith
        have h4 : (4 : ℝ) ^ m₀ = Real.exp (m₀ * Real.log 4) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        have hpk : p * k = (k : ℝ) / A := by rw [hp]; ring
        have hm : (m₀ : ℝ) ≤ p * k / 4 + 1 := by
          have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (k : ℝ) / (4 * A) by positivity)
          rw [← hm₀] at this
          have e : (k : ℝ) / (4 * A) = p * k / 4 := by rw [hp]; field_simp
          linarith
        have hlogε : Real.logb 2 (1 / ε) = -Real.log ε / Real.log 2 := by
          rw [Real.logb, one_div, Real.log_inv]
        rw [hlogε] at hk
        have hk2 : 4 * (-Real.log ε) ≤ p * k * Real.log 2 := by
          have e1 : 4 * (A : ℝ) * (-Real.log ε / Real.log 2) * (Real.log 2 / A) = 4 * (-Real.log ε) := by
            field_simp
          have e2 : (k : ℝ) * (Real.log 2 / A) = p * k * Real.log 2 := by rw [hp]; field_simp
          have hpos : 0 ≤ Real.log 2 / A := by positivity
          have := mul_le_mul_of_nonneg_right hk hpos
          rw [e1, e2] at this
          exact this
        have hpk0 : 0 ≤ p * k := mul_nonneg hp0.le (Nat.cast_nonneg _)
        have hexp : (m₀ : ℝ) * Real.log 4 + k * (-(3 * p / 4)) ≤ 2 * Real.log 2 + 2 * Real.log ε := by
          rw [hlog4]
          have hA1 : (m₀ : ℝ) * (2 * Real.log 2) ≤ (p * k / 4 + 1) * (2 * Real.log 2) :=
            mul_le_mul_of_nonneg_right hm (by positivity)
          have hA2 : p * k * (Real.log 2 / 2 - 3 / 4) ≤ p * k * (-(Real.log 2) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hpk0
          nlinarith
        calc (4 : ℝ) ^ m₀ * (1 - 3 * p / 4) ^ k
            ≤ Real.exp (m₀ * Real.log 4) * Real.exp (k * (-(3 * p / 4))) := by
              rw [h4]
              exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = Real.exp ((m₀ : ℝ) * Real.log 4 + k * (-(3 * p / 4))) := by rw [Real.exp_add]
          _ ≤ Real.exp (2 * Real.log 2 + 2 * Real.log ε) := Real.exp_le_exp.mpr hexp
          _ = 4 * ε ^ 2 := by
              rw [Real.exp_add, show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; norm_num,
                show 2 * Real.log ε = Real.log (ε ^ 2) by rw [Real.log_pow]; norm_num,
                Real.exp_log (by norm_num), Real.exp_log (by positivity)]
              norm_num
          _ ≤ ε := by nlinarith

end A8L67


open QuantumSepPoly.Frobenius QuantumSepPoly.Frobenius.Supplement A8L67 in
theorem solution (N A δ n m : ℕ) (η : ℝ) (t : ℕ) (ε : ℚ)
    (I : MaxCSP N 2 (Fin A)) (D : PMF (Fin N → Fin A)) (ξ : ℝ)
    (hN : 1 ≤ N) (hA : 1 ≤ A) (hI : Sparse I δ)
    (hη : 0 < η ∧ η < 1) (hp : Admissible η A δ ξ t ε)
    (hbranch : 4*registerCount N A ε ≤ n+m+2)
    (hD : ∀ z, D z ≠ 0 → cspValue I z = 1) :
    1-(ε : ℝ)/4 ≤ ((acceptance I (registerCount N A ε) *
      idealState (registerCount N A ε) D).trace).re := by
  set k := registerCount N A ε with hkdef
  obtain ⟨ht1, hε0q, _, htε⟩ := hp
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε0q
  have hε4 : (ε : ℝ) ≤ 1 / 4 := by
    have h1 : (ε : ℝ) ≤ t * ε := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      nlinarith
    linarith [hη.1]
  have hk : 4 * (A : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ k := by
    rw [hkdef]
    unfold registerCount
    refine le_trans ?_ (Nat.le_ceil _)
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  -- the value on one assignment
  have hz : ∀ z, D z ≠ 0 → 1 - (ε : ℝ) / 4 ≤ (qf (acceptance I k) (Psi z k)).re := by
    intro z hDz
    have hedge := edge_one I δ hI z (hD z hDz)
    set G : Matrix (Block N A k × Block N A k) (Block N A k × Block N A k) ℂ :=
      fun x y => (consistency I k + QuantumSepPoly.Frobenius.Supplement.uniformity N A k) x.1 y.1 *
        (if x.2 = y.2 then 1 else 0) +
        (if x.1 = y.1 then 1 else 0) *
          (consistency I k + QuantumSepPoly.Frobenius.Supplement.uniformity N A k) x.2 y.2 with hG
    have hacc : acceptance I k = (1/2 : ℂ) •
        (List.ofFn (fun l : Fin k => (1/2 : ℂ) • (1 + swapMatrix N A k l))).prod + (1/8 : ℂ) • G := by
      rw [hG]
      rfl
    have hsw : qf (List.ofFn (fun l : Fin k => (1/2 : ℂ) • (1 + swapMatrix N A k l))).prod
        (Psi z k) = 1 := by
      rw [qf_mulVec, swaps_fix, Psi_norm z k hN]
    have hGq := qf_G z k hN (consistency I k + QuantumSepPoly.Frobenius.Supplement.uniformity N A k) G hG
    rw [qf_add, qf_consistency I k hN z hedge, qf_uniformity z k hN hA] at hGq
    rw [hacc, qf_add, qf_smul, qf_smul, hsw, hGq]
    -- the uniformity value
    set F := (Finset.univ : Finset (Finset (Fin k))).filter
      (fun S => Nat.ceil ((k : ℝ) / (4 * A)) ≤ S.card) with hF
    have hU : (∑ S ∈ F, (1 / (A : ℂ)) ^ S.card * (1 - 1 / (A : ℂ)) ^ (k - S.card)) =
        ((∑ S ∈ F, (1 / (A : ℝ)) ^ S.card * (1 - 1 / (A : ℝ)) ^ (k - S.card) : ℝ) : ℂ) := by
      push_cast
      rfl
    have htot : (∑ S ∈ F, (1 / (A : ℝ)) ^ S.card * (1 - 1 / (A : ℝ)) ^ (k - S.card)) +
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter
          (fun S => ¬ (Nat.ceil ((k : ℝ) / (4 * A)) ≤ S.card)),
          (1 / (A : ℝ)) ^ S.card * (1 - 1 / (A : ℝ)) ^ (k - S.card)) = 1 := by
      rw [hF, Finset.sum_filter_add_sum_filter_not, Fin.sum_pow_mul_eq_add_pow]
      simp
    have htail := tail_bound k A hA ε hε0 hε4 hk
    rw [hU]
    set Ur : ℝ := ∑ S ∈ F, (1 / (A : ℝ)) ^ S.card * (1 - 1 / (A : ℝ)) ^ (k - S.card) with hUr
    have e : (1/2 : ℂ) * 1 + 1/8 * (2 * (1 + (Ur : ℂ))) = ((3/4 + Ur/4 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.ofReal_re]
    linarith
  -- the trace as an average over assignments
  have htr : (acceptance I k * idealState k D).trace =
      ∑ z, (((D z).toReal : ℝ) : ℂ) * qf (acceptance I k) (Psi z k) := by
    unfold idealState
    rw [Matrix.mul_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
    congr 1
    exact trace_mul_pure _ _
  have hsum : ∑ z, (D z).toReal = 1 := by
    have h1 : ∑ z, D z = 1 := by
      have := D.tsum_coe
      rwa [tsum_fintype] at this
    rw [← ENNReal.toReal_sum (fun z _ => D.apply_ne_top z), h1, ENNReal.toReal_one]
  rw [htr, Complex.re_sum]
  simp only [Complex.re_ofReal_mul]
  calc 1 - (ε : ℝ) / 4 = ∑ z, (D z).toReal * (1 - (ε : ℝ) / 4) := by
        rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ z, (D z).toReal * (qf (acceptance I k) (Psi z k)).re := by
        apply Finset.sum_le_sum
        intro z _
        by_cases hDz : D z = 0
        · rw [hDz]; simp
        · exact mul_le_mul_of_nonneg_left (hz z hDz) ENNReal.toReal_nonneg
