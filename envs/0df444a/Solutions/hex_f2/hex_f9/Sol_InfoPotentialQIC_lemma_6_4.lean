-- Prove2me | solution 1 for InfoPotentialQIC.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:26:13.319492+00:00
-- url     : https://prove2.me/submissions/d241d325-4683-4e2d-ac30-eeabb1dbf74c

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND
import Theorems.hex_b3.hex_94.Thm_InfoPotentialQIC_lemma_3_3
import Theorems.hex_08.hex_21.Thm_InfoPotentialQIC_lemma_3_4

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC.Aux64

open InfoPotentialQIC

/-- The selection (partial permutation) matrix of a map. -/
def selM {I J : Type} [DecidableEq J] (f : I → J) : Matrix J I ℂ :=
  fun j i => if j = f i then 1 else 0

theorem selM_iso {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : I → J) (hf : Function.Injective f) : (selM f)ᴴ * selM f = 1 := by
  ext i i'
  simp only [selM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (f i)]
  · simp [hf.eq_iff]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem selM_compress {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (f : I → J) (ρ : Matrix J J ℂ) : (selM f)ᴴ * ρ * selM f = ρ.submatrix f f := by
  ext i i'
  simp only [selM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem selM_expand {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : I → J) (hf : Function.Injective f) (ρ : Matrix J J ℂ)
    (hρ : ∀ j j', ρ j j' ≠ 0 → (∃ i, f i = j) ∧ (∃ i', f i' = j')) :
    selM f * ρ.submatrix f f * (selM f)ᴴ = ρ := by
  ext j j'
  simp only [selM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  by_cases h : ρ j j' = 0
  · rw [h]
    apply Finset.sum_eq_zero
    intro i' _
    split_ifs with h1
    · apply Finset.sum_eq_zero
      intro i _
      split_ifs with h2
      · subst h1; subst h2; exact h
      · rfl
    · rfl
  · obtain ⟨⟨i, rfl⟩, ⟨i', rfl⟩⟩ := hρ j j' h
    rw [Finset.sum_eq_single i']
    · rw [if_pos rfl, Finset.sum_eq_single i]
      · rw [if_pos rfl]
      · intro k _ hk; rw [if_neg (fun h' => hk (hf h').symm)]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · intro k _ hk
      rw [if_neg (fun h' => hk (hf h').symm)]
    · intro hh; exact absurd (Finset.mem_univ _) hh

theorem kron_selM {T K K' : Type} [Fintype T] [DecidableEq T] [DecidableEq K']
    (f : K → K') : ((1 : Matrix T T ℂ) ⊗ₖ selM f) = selM (fun i : T × K => (i.1, f i.2)) := by
  ext ⟨t, k'⟩ ⟨t', k⟩
  simp only [Matrix.kronecker_apply, Matrix.one_apply, selM, Prod.mk.injEq]
  by_cases h1 : t = t' <;> by_cases h2 : k' = f k <;> simp [h1, h2]

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The embedding `T ⊗ Q ⊗ B → T ⊗ R_Y ⊗ Y ⊗ B`, `|t, q, b⟩ ↦ |t, q, q, b⟩`. -/
def emb {B : Type} : X × (Y × B) → X × (Y × (Y × B)) := fun i => (i.1, (i.2.1, (i.2.1, i.2.2)))

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem emb_inj {B : Type} : Function.Injective (emb (X := X) (Y := Y) (B := B)) := by
  rintro ⟨t, q, b⟩ ⟨t', q', b'⟩ h
  simp only [emb, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  subst h1; subst h2; subst h4; rfl

/-- `cohTK` vanishes off the diagonal of `R_Y Y`. -/
theorem cohTK_supp {A B : Reg} (μ : X × Y → ℝ) (F : X → Y → A × B → ℂ)
    (j j' : X × (Y × (Y × B))) (h : Steps.cohTK μ F j j' ≠ 0) :
    (∃ i, emb i = j) ∧ (∃ i', emb i' = j') := by
  have h1 : j.2.2.1 = j.2.1 := by
    by_contra hne
    apply h
    simp only [Steps.cohTK, reduce]
    apply Finset.sum_eq_zero
    intro k _
    simp [hne]
  have h2 : j'.2.2.1 = j'.2.1 := by
    by_contra hne
    apply h
    simp only [Steps.cohTK, reduce]
    apply Finset.sum_eq_zero
    intro k _
    simp [hne]
  obtain ⟨t, r, y, b⟩ := j
  obtain ⟨t', r', y', b'⟩ := j'
  simp only at h1 h2
  subst h1; subst h2
  exact ⟨⟨(t, (y, b)), rfl⟩, ⟨(t', (y', b')), rfl⟩⟩

theorem reduce_psd {I J : Type} [Fintype I] [Fintype J] (ψ : I × J → ℂ) :
    (reduce ψ).PosSemidef := by
  have e : reduce ψ = ∑ j : J, Matrix.vecMulVec (fun i => ψ (i, j)) (star (fun i => ψ (i, j))) := by
    ext i i'
    simp [reduce, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [e]
  exact Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_vecMulVec_self_star _)

theorem trace_reduce {I J : Type} [Fintype I] [Fintype J] (ψ : I × J → ℂ) :
    (reduce ψ).trace = ∑ p, ((‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, reduce, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.mul_conj']
  push_cast
  ring

theorem cohTK_density {A B : Reg} (μ : X × Y → ℝ) (hμ : IsDist μ) (F : X → Y → A × B → ℂ)
    (hF : ∀ x y, ∑ p, ‖F x y p‖ ^ 2 = 1) : IsDensity (Steps.cohTK μ F) := by
  refine ⟨reduce_psd _, ?_⟩
  unfold Steps.cohTK
  rw [trace_reduce]
  have e : ∀ p : (X × (Y × (Y × B))) × (X × A),
      ‖(if p.2.1 = p.1.1 ∧ p.1.2.2.1 = p.1.2.1 then
        (Real.sqrt (μ (p.1.1, p.1.2.1)) : ℂ) * F p.1.1 p.1.2.1 (p.2.2, p.1.2.2.2) else 0)‖ ^ 2 =
      if p.2.1 = p.1.1 ∧ p.1.2.2.1 = p.1.2.1 then
        μ (p.1.1, p.1.2.1) * ‖F p.1.1 p.1.2.1 (p.2.2, p.1.2.2.2)‖ ^ 2 else 0 := by
    intro p
    split_ifs
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hμ.1 _)]
    · simp
  simp only [e]
  have e2 : (∑ p : (X × (Y × (Y × B))) × (X × A),
      ((if p.2.1 = p.1.1 ∧ p.1.2.2.1 = p.1.2.1 then
        μ (p.1.1, p.1.2.1) * ‖F p.1.1 p.1.2.1 (p.2.2, p.1.2.2.2)‖ ^ 2 else 0 : ℝ) : ℂ)) =
      ((∑ xy : X × Y, μ xy * ∑ q : A × B, ‖F xy.1 xy.2 q‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_eq_single r]
    · calc _ = ∑ b : B, ∑ a : A, ((μ (t, r) * ‖F t r (a, b)‖ ^ 2 : ℝ) : ℂ) := by
              apply Finset.sum_congr rfl
              intro b _
              rw [Finset.sum_eq_single t]
              · simp
              · intro x' _ hx'
                apply Finset.sum_eq_zero
                intro a _
                simp [hx']
              · intro hh; exact absurd (Finset.mem_univ _) hh
        _ = _ := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro a _
              apply Finset.sum_congr rfl
              intro b _
              push_cast
              ring
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro x' _
      apply Finset.sum_eq_zero
      intro a _
      simp [hy]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  rw [e2]
  simp only [hF, mul_one]
  exact_mod_cast hμ.2

theorem submatrix_density {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : I → J) (hf : Function.Injective f) (ρ : Matrix J J ℂ) (hρ : IsDensity ρ)
    (hsupp : ∀ j j', ρ j j' ≠ 0 → (∃ i, f i = j) ∧ (∃ i', f i' = j')) :
    IsDensity (ρ.submatrix f f) := by
  refine ⟨hρ.1.submatrix f, ?_⟩
  have h := selM_expand f hf ρ hsupp
  have htr := congrArg Matrix.trace h
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, selM_iso f hf, Matrix.one_mul, hρ.2] at htr
  exact htr

theorem traceC_eq_sum {T K C : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) :
    traceC ω = ∑ c : C, ω.submatrix (fun i : T × K => (i.1, (i.2, c)))
      (fun i : T × K => (i.1, (i.2, c))) := by
  ext i i'
  simp [traceC, Matrix.sum_apply]

theorem traceC_density {T K C : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) (hω : IsDensity ω) :
    IsDensity (traceC ω) := by
  refine ⟨?_, ?_⟩
  · rw [traceC_eq_sum]
    exact Matrix.posSemidef_sum _ (fun c _ => hω.1.submatrix _)
  · rw [← hω.2]
    simp only [Matrix.trace, Matrix.diag, traceC, Fintype.sum_prod_type]

theorem kron_conj_apply {T K K' : Type} [Fintype T] [DecidableEq T] [Fintype K] [Fintype K']
    (W : Matrix K' K ℂ) (κ : Matrix (T × K) (T × K) ℂ) (t t' : T) (r r' : K') :
    (((1 : Matrix T T ℂ) ⊗ₖ W) * κ * ((1 : Matrix T T ℂ) ⊗ₖ W)ᴴ) (t, r) (t', r') =
      ∑ k, ∑ k', W r k * κ (t, k) (t', k') * conj (W r' k') := by
  have h1 : ∀ (s : T) (k : K), ((1 : Matrix T T ℂ) ⊗ₖ W) (t, r) (s, k) =
      if t = s then W r k else 0 := by
    intro s k
    simp [Matrix.kronecker_apply, Matrix.one_apply]
  have h2 : ∀ (s : T) (k : K), ((1 : Matrix T T ℂ) ⊗ₖ W)ᴴ (s, k) (t', r') =
      if t' = s then conj (W r' k) else 0 := by
    intro s k
    simp only [Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply]
    split_ifs <;> simp [Complex.star_def]
  have h3 : ∀ (s' : T) (k' : K), (((1 : Matrix T T ℂ) ⊗ₖ W) * κ) (t, r) (s', k') =
      ∑ k, W r k * κ (t, k) (s', k') := by
    intro s' k'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single t]
    · simp [h1]
    · intro s hs
      simp [h1, Ne.symm hs]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single t']
  · simp only [h2, h3, if_true, Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro s hs
    simp [h2, Ne.symm hs]

/-- The closed form of the compressed initial state. -/
theorem init_compress {A B : Reg} (μ : X × Y → ℝ) (θ : A × B → ℂ) (t t' : X) (q q' : Y)
    (b b' : B) :
    (Steps.cohTK (A := A) μ (fun _ _ => θ)) (t, (q, (q, b))) (t', (q', (q', b'))) =
      if t = t' then (Real.sqrt (μ (t, q)) : ℂ) * Real.sqrt (μ (t, q')) *
        ∑ a, θ (a, b) * conj (θ (a, b')) else 0 := by
  simp only [Steps.cohTK, reduce, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single t]
  · by_cases h : t = t'
    · subst h
      simp only [and_self, if_true, map_mul, Complex.conj_ofReal, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    · simp [h]
  · intro x hx
    simp [hx]

section Helpers63

variable {X Y O : Type}

theorem isometry_normSq {A K : Type} [Fintype A] [DecidableEq A] [Fintype K] (U : Matrix K A ℂ)
    (hU : Uᴴ * U = 1) (v : A → ℂ) : ∑ k, ‖∑ a, U k a * v a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  have h1 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  have h2 : ∀ w : K → ℂ, ((star w ⬝ᵥ w : ℂ)).re = ∑ k, ‖w k‖ ^ 2 := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h3 : ∀ w : A → ℂ, ((star w ⬝ᵥ w : ℂ)).re = ∑ a, ‖w a‖ ^ 2 := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← h3 v, ← h1, h2]
  rfl

theorem run_norm [Fintype O] (x : X) (y : Y) : ∀ {A B : Reg} (s : Steps X Y O A B), s.IsValid →
    ∀ ψ : A × B → ℂ, ∑ p, ‖s.run x y ψ p‖ ^ 2 = ∑ p, ‖ψ p‖ ^ 2
  | _, _, .done E, _, ψ => rfl
  | _, _, .alice W q U rest, h, ψ => by
      have hU := h.1 x
      refine (run_norm x y rest h.2 _).trans ?_
      calc ∑ p : W × (_ × Fin (2 ^ q)), ‖∑ a, U x (p.1, p.2.2) a * ψ (a, p.2.1)‖ ^ 2
          = ∑ b, ∑ k : W × Fin (2 ^ q), ‖∑ a, U x k a * ψ (a, b)‖ ^ 2 := by
            simp only [Fintype.sum_prod_type]
            rw [Finset.sum_comm]
        _ = ∑ b, ∑ a, ‖ψ (a, b)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro b _
            exact isometry_normSq (U x) hU (fun a => ψ (a, b))
        _ = ∑ p, ‖ψ p‖ ^ 2 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
  | _, _, .bob W q U rest, h, ψ => by
      have hU := h.1 y
      refine (run_norm x y rest h.2 _).trans ?_
      calc ∑ p : (_ × Fin (2 ^ q)) × W, ‖∑ b, U y (p.2, p.1.2) b * ψ (p.1.1, b)‖ ^ 2
          = ∑ a, ∑ k : W × Fin (2 ^ q), ‖∑ b, U y k b * ψ (a, b)‖ ^ 2 := by
            simp only [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_comm]
        _ = ∑ a, ∑ b, ‖ψ (a, b)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro a _
            exact isometry_normSq (U y) hU (fun b => ψ (a, b))
        _ = ∑ p, ‖ψ p‖ ^ 2 := by
            rw [Fintype.sum_prod_type]

theorem re_dot_self {n : Type} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem applyLocal_eq {A B : Type} [Fintype A] [Fintype B] (UA : Matrix A A ℂ)
    (UB : Matrix B B ℂ) (ψ : A × B → ℂ) : applyLocal UA UB ψ = (UA ⊗ₖ UB) *ᵥ ψ := by
  ext ⟨a, b⟩
  simp only [applyLocal, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]

theorem dot_unitary {n : Type} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) (hK : Kᴴ * K = 1)
    (v w : n → ℂ) : star (K *ᵥ v) ⬝ᵥ (K *ᵥ w) = star v ⬝ᵥ w := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hK, Matrix.one_mulVec]

end Helpers63

theorem mu0_isDist' : IsDist mu0 := by
  refine ⟨fun xy => ?_, ?_⟩
  · unfold mu0
    split_ifs <;> norm_num
  · simp [mu0, Fintype.sum_prod_type]
    norm_num

theorem muP_isDist (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : IsDist (muP p) := by
  obtain ⟨h0, h1⟩ := hp
  refine ⟨fun xy => ?_, ?_⟩
  · unfold muP
    have := mu0_isDist'.1 xy
    have : 0 ≤ 1 - p := by linarith
    split_ifs <;> positivity
  · simp only [muP, Finset.sum_add_distrib, ← Finset.mul_sum, mu0_isDist'.2]
    simp [Fintype.sum_prod_type]

theorem alphaAND_isPosDefDensity' : IsPosDefDensity alphaAND := by
  refine ⟨?_, ?_⟩
  · unfold alphaAND
    apply Matrix.PosDef.diagonal
    intro b
    cases b <;> simp <;> norm_num
  · simp [alphaAND, Matrix.trace_diagonal]
    norm_num

end InfoPotentialQIC.Aux64

open InfoPotentialQIC InfoPotentialQIC.Aux64 in
theorem solution {O : Type} [Fintype O] (P : SafeProtocol Bool Bool O) (hP : P.IsValid)
    (UA : Matrix P.steps.finA P.steps.finA ℂ) (UB : Matrix P.steps.finB P.steps.finB ℂ)
    (hUA : IsUnitaryMat UA) (hUB : IsUnitaryMat UB) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    infoPotential alphaAND (reduceToTQ (P.finalTKCorrected UA UB p)) -
        infoPotential alphaAND (reduceToTQ (P.initTK p)) ≤
      infoPotential alphaAND (P.finalTKCorrected UA UB p) - infoPotential alphaAND (P.initTK p) := by
  have hα := alphaAND_isPosDefDensity'
  have hμ : IsDist (muP p) := muP_isDist p hp
  have h33 := (InfoPotentialQIC.lemma_3_3 (I := Unit) (C := Unit) 1 one_pos 0 0
    Matrix.PosSemidef.zero Matrix.PosSemidef.zero le_rfl).2
  -- the restriction of `R_Y Y` to its diagonal is an isometric compression
  have key : ∀ {A B : Reg} (F : Bool → Bool → A × B → ℂ), (∀ x y, ∑ q, ‖F x y q‖ ^ 2 = 1) →
      infoPotential alphaAND (Steps.cohTK (muP p) F) =
        infoPotential alphaAND ((Steps.cohTK (muP p) F).submatrix emb emb) ∧
      IsDensity ((Steps.cohTK (muP p) F).submatrix emb emb) := by
    intro A B F hF
    have hρ : IsDensity (Steps.cohTK (muP p) F) := cohTK_density _ hμ F hF
    have hsupp := cohTK_supp (muP p) F
    have hσ := submatrix_density emb emb_inj _ hρ hsupp
    refine ⟨?_, hσ⟩
    have hexp := selM_expand emb emb_inj _ hsupp
    have he : Function.Injective (fun q : Bool × B => (q.1, (q.1, q.2))) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      subst h1; subst h3; rfl
    have hk : ((1 : Matrix Bool Bool ℂ) ⊗ₖ selM (fun q : Bool × B => (q.1, (q.1, q.2)))) =
        selM emb := kron_selM _
    have h34 := InfoPotentialQIC.lemma_3_4 alphaAND hα
      (selM (fun q : Bool × B => (q.1, (q.1, q.2)))) (selM_iso _ he) _ hσ
    rw [hk, hexp] at h34
    exact h34
  -- the final state
  have hFf : ∀ x y, ∑ q, ‖P.corrected UA UB x y q‖ ^ 2 = 1 := by
    intro x y
    have hK : ((if x then UA else 1) ⊗ₖ (if y then UB else 1))ᴴ *
        ((if x then UA else 1) ⊗ₖ (if y then UB else 1)) = 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      have h1 : (if x then UA else 1)ᴴ * (if x then UA else 1) = 1 := by
        split_ifs
        · exact hUA.1
        · simp
      have h2 : (if y then UB else 1)ᴴ * (if y then UB else 1) = 1 := by
        split_ifs
        · exact hUB.1
        · simp
      rw [h1, h2, Matrix.one_kronecker_one]
    rw [← re_dot_self, SafeProtocol.corrected, applyLocal_eq, dot_unitary _ hK, re_dot_self]
    exact (run_norm x y P.steps hP.2 P.θ).trans hP.1
  obtain ⟨hVf, hσf⟩ := key (P.corrected UA UB) hFf
  have hredf : infoPotential alphaAND (reduceToTQ (P.finalTKCorrected UA UB p)) ≤
      infoPotential alphaAND (P.finalTKCorrected UA UB p) := by
    have := h33 Bool Bool P.steps.finB alphaAND hα _ hσf
    unfold SafeProtocol.finalTKCorrected
    rw [hVf]
    exact this
  -- the initial state
  have hFi : ∀ x y, ∑ q, ‖(fun (_ : Bool) (_ : Bool) => P.θ) x y q‖ ^ 2 = 1 := fun x y => hP.1
  obtain ⟨hVi, hσi⟩ := key (A := P.A0) (fun _ _ => P.θ) hFi
  set σi := (Steps.cohTK (A := P.A0) (muP p) (fun _ _ => P.θ)).submatrix emb emb with hσi_def
  set κ := traceC σi with hκ_def
  have hκ : IsDensity κ := traceC_density σi hσi
  have hθ : ∑ a, ∑ b, ‖P.θ (a, b)‖ ^ 2 = 1 := by
    rw [← Fintype.sum_prod_type']
    exact hP.1
  have hθC : ∑ a, ∑ b, star (P.θ (a, b)) * P.θ (a, b) = 1 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hθ
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Complex.star_def, Complex.conj_mul']
  set W' : Matrix ((Bool × P.B0) × P.A0) Bool ℂ :=
    Matrix.of fun r q => if r.1.1 = q then P.θ (r.2, r.1.2) else 0 with hW'
  have hW'iso : IsIsometry W' := by
    ext q q'
    simp only [hW', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single q]
    · by_cases h : q = q'
      · subst h
        simp only [if_true]
        rw [Finset.sum_comm]
        exact hθC
      · simp [h]
    · intro q1 hq1
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro a _
      simp [hq1]
  set ω := ((1 : Matrix Bool Bool ℂ) ⊗ₖ W') * κ * ((1 : Matrix Bool Bool ℂ) ⊗ₖ W')ᴴ with hω_def
  have hωd : IsDensity ω := by
    refine ⟨hκ.1.mul_mul_conjTranspose_same _, ?_⟩
    rw [hω_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hW'iso,
      Matrix.one_kronecker_one, Matrix.one_mul, hκ.2]
  have hκ_closed : ∀ t t' q q', κ (t, q) (t', q') =
      if t = t' then (Real.sqrt (muP p (t, q)) : ℂ) * Real.sqrt (muP p (t, q')) else 0 := by
    intro t t' q q'
    simp only [hκ_def, traceC, hσi_def, Matrix.submatrix_apply, emb, init_compress]
    by_cases h : t = t'
    · subst h
      simp only [if_true, ← Finset.mul_sum]
      have : ∑ c : P.B0, ∑ a : P.A0, P.θ (a, c) * conj (P.θ (a, c)) = 1 := by
        rw [Finset.sum_comm, ← hθC]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [Complex.star_def, mul_comm]
      rw [this, mul_one]
    · simp [h]
  have htrC : traceC ω = σi := by
    ext ⟨t, q, b⟩ ⟨t', q', b'⟩
    simp only [traceC, hω_def, kron_conj_apply]
    simp only [hσi_def, Matrix.submatrix_apply, emb, init_compress, hκ_closed, hW',
      Matrix.of_apply]
    by_cases h : t = t'
    · subst h
      simp only [if_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single q, Finset.sum_eq_single q']
      · simp only [if_true]
        ring
      · intro k _ hk
        simp [Ne.symm hk]
      · intro hh; exact absurd (Finset.mem_univ _) hh
      · intro k _ hk
        apply Finset.sum_eq_zero
        intro k' _
        simp [Ne.symm hk]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · simp [h]
  have hiniti : infoPotential alphaAND (P.initTK p) ≤
      infoPotential alphaAND (reduceToTQ (P.initTK p)) := by
    have e1 : infoPotential alphaAND (P.initTK p) = infoPotential alphaAND σi := hVi
    have e2 : infoPotential alphaAND (traceC ω) ≤ infoPotential alphaAND ω :=
      h33 Bool (Bool × P.B0) P.A0 alphaAND hα ω hωd
    have e3 : infoPotential alphaAND ω = infoPotential alphaAND κ :=
      InfoPotentialQIC.lemma_3_4 alphaAND hα W' hW'iso κ hκ
    have e4 : reduceToTQ (P.initTK p) = κ := rfl
    rw [e1, e4, ← htrC]
    rw [htrC] at e2
    rw [← e3]
    rw [htrC]
    exact e2
  linarith
