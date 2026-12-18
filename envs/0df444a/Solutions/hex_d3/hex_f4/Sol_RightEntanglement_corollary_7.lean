-- Prove2me | solution 1 for RightEntanglement.corollary_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:18:36.472283+00:00
-- url     : https://prove2.me/submissions/3439bcdb-a44a-433c-aa45-174b69505ce1

import Mathlib
import Definitions.hex_cd.hex_74.Def_RightEntanglement_ZeroError
import Theorems.hex_7f.hex_ca.Thm_RightEntanglement_lemma_5
import Theorems.hex_01.hex_19.Thm_RightEntanglement_theorem_6

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

open RightEntanglement

namespace RE7

variable {d : ℕ}

lemma coeff_psiD (lam : Fin d → ℝ) : coeffMat (psiD lam) = diagonal (fun r => ((lam r : ℝ) : ℂ)) := by
  ext i j
  simp only [coeffMat, psiD, Matrix.of_apply, diagonal_apply]

noncomputable def cr (lam : Fin d → ℝ) (r : Fin d) : ℝ := Real.sqrt (lam r) / Real.sqrt (∑ s, lam s)

lemma coeff_chiD (lam : Fin d → ℝ) : coeffMat (chiD lam) = diagonal (fun r => ((cr lam r : ℝ) : ℂ)) := by
  ext i j
  simp only [coeffMat, chiD, Matrix.of_apply, diagonal_apply, cr]

lemma rank_diag_pos (w : Fin d → ℝ) (hw : ∀ r, w r ≠ 0) :
    (diagonal (fun r => ((w r : ℝ) : ℂ))).rank = d := by
  rw [Matrix.rank_diagonal]
  have : Fintype.card {i // ((w i : ℝ) : ℂ) ≠ 0} = Fintype.card (Fin d) := by
    apply Fintype.card_congr
    exact Equiv.subtypeUnivEquiv (fun i => by exact_mod_cast hw i)
  rw [this, Fintype.card_fin]

lemma maxEnt_diag (a : Fin d → ℝ) (ha : ∀ r, 0 < a r) :
    (diagonal (fun r => ((a r : ℝ) : ℂ)) * diagonal (fun r => ((a r : ℝ) : ℂ)) =
      (diagonal (fun r => ((a r : ℝ) : ℂ)) * diagonal (fun r => ((a r : ℝ) : ℂ))).trace •
        diagonal (fun r => ((a r : ℝ) : ℂ))) ↔ ∀ r, a r = ∑ s, a s ^ 2 := by
  rw [diagonal_mul_diagonal, trace_diagonal, ← diagonal_smul]
  have hsum : (∑ s, ((a s : ℝ) : ℂ) * ((a s : ℝ) : ℂ)) = (((∑ s, a s ^ 2) : ℝ) : ℂ) := by
    push_cast; exact Finset.sum_congr rfl (fun s _ => by ring)
  rw [hsum]
  constructor
  · intro h r
    have h1 := congrFun (diagonal_injective h) r
    have h2 : ((a r * a r : ℝ) : ℂ) = (((∑ s, a s ^ 2) * a r : ℝ) : ℂ) := by
      push_cast
      simpa [Pi.smul_apply, smul_eq_mul] using h1
    have h3 := Complex.ofReal_injective h2
    have := ha r
    nlinarith [h3]
  · intro h
    congr 1
    funext r
    rw [Pi.smul_apply, smul_eq_mul, ← h r]


lemma reducedA_diag (w : Fin d → ℝ) (ψ : Fin d × Fin d → ℂ)
    (h : coeffMat ψ = diagonal (fun r => ((w r : ℝ) : ℂ))) :
    reducedA ψ = diagonal (fun r => ((w r ^ 2 : ℝ) : ℂ)) := by
  unfold reducedA
  rw [h, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1; funext r
  simp [pow_two]

lemma maxEnt_iff (lam : Fin d → ℝ) (hlam : ∀ r, 0 < lam r) (hnorm : ∑ r, lam r ^ 2 = 1) :
    (IsMaxEntangled (psiD lam) ↔ IsMaxEntangled (chiD lam)) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hnorm
    · exact h
  set Λ := ∑ s, lam s with hΛ
  have hΛ0 : 0 < Λ := Finset.sum_pos (fun r _ => hlam r) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hcr2 : ∀ r, cr lam r ^ 2 = lam r / Λ := by
    intro r; unfold cr
    rw [div_pow, Real.sq_sqrt (hlam r).le, Real.sq_sqrt hΛ0.le]
  unfold IsMaxEntangled
  rw [reducedA_diag lam (psiD lam) (coeff_psiD lam), reducedA_diag (cr lam) (chiD lam) (coeff_chiD lam)]
  rw [maxEnt_diag _ (fun r => by have := hlam r; positivity),
    maxEnt_diag _ (fun r => by rw [hcr2 r]; exact div_pos (hlam r) hΛ0)]
  simp_rw [hcr2]
  have hsum2 : ∑ s, (lam s / Λ) ^ 2 = 1 / Λ ^ 2 := by
    simp_rw [div_pow]; rw [← Finset.sum_div, hnorm]
  simp only [hsum2]
  constructor
  · intro h r
    -- all `lam` are equal
    set c := ∑ s, (lam s ^ 2) ^ 2
    have heq : ∀ s, lam s = Real.sqrt c := by
      intro s
      have := h s
      rw [← this, Real.sqrt_sq (hlam s).le]
    set μ := Real.sqrt c
    have hμ : 0 < μ := by rw [← heq r]; exact hlam r
    have hΛμ : Λ = d * μ := by rw [hΛ]; simp [heq]
    have hn : (d : ℝ) * μ ^ 2 = 1 := by rw [← hnorm]; simp [heq]
    rw [heq r, hΛμ]
    field_simp
    nlinarith [hn]
  · intro h r
    have heq : ∀ s, lam s = 1 / Λ := by
      intro s
      calc lam s = lam s / Λ * Λ := by field_simp
        _ = 1 / Λ ^ 2 * Λ := by rw [h s]
        _ = 1 / Λ := by field_simp
    have hn : (d : ℝ) * (1 / Λ) ^ 2 = 1 := by
      have : ∑ s, lam s ^ 2 = (d : ℝ) * (1 / Λ) ^ 2 := by
        rw [Finset.sum_congr rfl (fun s _ => by rw [heq s])]
        simp [Finset.sum_const]
      linarith
    have hsum4 : ∑ s, (lam s ^ 2) ^ 2 = (d : ℝ) * ((1 / Λ) ^ 2) ^ 2 := by
      rw [Finset.sum_congr rfl (fun s _ => by rw [heq s])]
      simp [Finset.sum_const]
    rw [hsum4, heq r]
    nlinarith [hn]


noncomputable def Dm (lam : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ := diagonal (fun r => ((lam r : ℝ) : ℂ))

lemma corr_psiD (lam : Fin d → ℝ) (E F : Matrix (Fin d) (Fin d) ℂ) :
    corr (psiD lam) E F = (E * Dm lam * Fᵀ * Dm lam).trace.re := by
  unfold corr
  congr 1
  have hR : (E * Dm lam * Fᵀ * Dm lam).trace =
      ∑ i, ∑ k, ((lam i : ℝ) : ℂ) * ((lam k : ℝ) : ℂ) * E i k * F i k := by
    unfold Dm
    simp only [trace, diag, Matrix.mul_diagonal]
    simp only [mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
    ring
  have hL : star (psiD lam) ⬝ᵥ ((E ⊗ₖ F) *ᵥ psiD lam) =
      ∑ i, ∑ k, ((lam i : ℝ) : ℂ) * ((lam k : ℝ) : ℂ) * E i k * F i k := by
    simp only [dotProduct, mulVec, kroneckerMap_apply, psiD, Pi.star_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp only [if_true, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_eq_single k]
      · simp only [if_true, Complex.star_def, Complex.conj_ofReal]
        ring
      · intro l _ hl; simp [Ne.symm hl]
      · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [hL, hR]

lemma reducedB_chiD (lam : Fin d → ℝ) (hlam : ∀ r, 0 < lam r) :
    reducedB (chiD lam) = diagonal (fun r => ((lam r / ∑ s, lam s : ℝ) : ℂ)) := by
  unfold reducedB
  rw [coeff_chiD, diagonal_transpose, diagonal_map (by simp), diagonal_mul_diagonal]
  congr 1; funext r
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  unfold cr
  by_cases hΛ : (∑ s, lam s) = 0
  · simp [hΛ]
  · rw [div_mul_div_comm, Real.mul_self_sqrt (hlam r).le,
      Real.mul_self_sqrt (by
        rcases (lt_or_eq_of_le (Finset.sum_nonneg (fun s _ => (hlam s).le) :
          (0 : ℝ) ≤ ∑ s, lam s)) with h | h
        · exact h.le
        · exact absurd h.symm hΛ)]


section Gen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tr_psd_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  set s := CFC.sqrt B with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hss : s * s = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have htr : (A * B).trace = (s * A * sᴴ).trace := by
    rw [← hss, hs.1.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [htr]
  exact (hA.mul_mul_conjTranspose_same s).trace_nonneg


open scoped MatrixOrder in
/-- `Bᴴ A B = 0` with `A ⪰ 0` forces `A B = 0`. -/
lemma mul_eq_zero_of_conj {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (h : Bᴴ * A * B = 0) :
    A * B = 0 := by
  set s := CFC.sqrt A with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hss : s * s = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have h1 : (s * B)ᴴ * (s * B) = 0 := by
    rw [conjTranspose_mul, hs.1.eq, Matrix.mul_assoc, ← Matrix.mul_assoc s s B, hss,
      ← Matrix.mul_assoc]
    exact h
  have h2 : s * B = 0 := conjTranspose_mul_self_eq_zero.mp h1
  rw [← hss, Matrix.mul_assoc, h2, Matrix.mul_zero]

open scoped MatrixOrder in
/-- For `A, B ⪰ 0`, `tr (A B) = 0` forces `A B = 0`. -/
lemma mul_eq_zero_of_trace {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (A * B).trace = 0) : A * B = 0 := by
  set s := CFC.sqrt A with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hss : s * s = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  -- `tr (A B) = tr (sᴴ B s)`
  have htr : (sᴴ * B * s).trace = 0 := by
    rw [hs.1.eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hss]
    exact h
  have hpsd : (sᴴ * B * s).PosSemidef := hB.conjTranspose_mul_mul_same s
  have h0 : sᴴ * B * s = 0 := hpsd.trace_eq_zero_iff.mp htr
  have h1 : B * s = 0 := mul_eq_zero_of_conj hB h0
  -- `A B = s s B = s (B s)ᴴ = 0`
  have h2 : s * B = 0 := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, hs.1.eq, hB.1.eq, conjTranspose_zero] at this
  rw [← hss, Matrix.mul_assoc, h2, Matrix.mul_zero]

open scoped MatrixOrder in
lemma trace_mul_psd_nonneg' {E ρ : Matrix ι ι ℂ} (hE : E.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (E * ρ).trace.re := by
  set s := CFC.sqrt ρ with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hss : s * s = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have htr : (E * ρ).trace = (s * E * sᴴ).trace := by
    rw [← hss, hs.1.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 := (hE.mul_mul_conjTranspose_same s).trace_nonneg
  rw [htr]
  exact (Complex.nonneg_iff.mp h2).1


/-- Existence of the support projection of a positive semidefinite matrix. -/
lemma exists_suppProj {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) : ∃ P, IsSuppProj σ P := by
  set U : Matrix ι ι ℂ := (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set d : ι → ℝ := hσ.1.eigenvalues with hd
  have hspec : σ = U * diagonal (fun k => (d k : ℂ)) * Uᴴ := by
    conv_lhs => rw [hσ.1.spectral_theorem]
    rfl
  have hUU : Uᴴ * U = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  set e : ι → ℂ := fun k => if d k = 0 then 0 else 1 with he
  refine ⟨U * diagonal e * Uᴴ, ?_, ?_, ?_, ?_⟩
  · -- Hermitian
    unfold Matrix.IsHermitian
    have hse : star e = e := by
      funext k
      simp only [he, Pi.star_apply]
      split_ifs <;> simp
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      hse, Matrix.mul_assoc]
  · -- idempotent
    have : U * diagonal e * Uᴴ * (U * diagonal e * Uᴴ) =
        U * (diagonal e * (Uᴴ * U) * diagonal e) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    have hee : (fun i => e i * e i) = e := by
      funext k
      simp only [he]
      split_ifs <;> simp
    rw [this, hUU, Matrix.mul_one, diagonal_mul_diagonal, hee]
  · -- `P σ = σ`
    rw [hspec]
    have : U * diagonal e * Uᴴ * (U * diagonal (fun k => (d k : ℂ)) * Uᴴ) =
        U * (diagonal e * (Uᴴ * U) * diagonal (fun k => (d k : ℂ))) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    have hed : (fun i => e i * (d i : ℂ)) = (fun i => (d i : ℂ)) := by
      funext k
      simp only [he]
      split_ifs with h
      · simp [h]
      · simp
    rw [this, hUU, Matrix.mul_one, diagonal_mul_diagonal, hed]
  · -- kernel
    intro v hv
    rw [hspec] at hv
    have h1 : diagonal (fun k => (d k : ℂ)) *ᵥ (Uᴴ *ᵥ v) = 0 := by
      have := congrArg (fun w => Uᴴ *ᵥ w) hv
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul] at this
      rw [Matrix.mulVec_mulVec]
      exact this
    have h2 : diagonal e *ᵥ (Uᴴ *ᵥ v) = 0 := by
      funext k
      have := congrFun h1 k
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at this ⊢
      simp only [he]
      split_ifs with h
      · simp
      · have hk : (d k : ℂ) ≠ 0 := by exact_mod_cast h
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' hk
        · rw [h', mul_zero]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]


lemma eq_zero_of_mulVec {A : Matrix ι ι ℂ} (h : ∀ v, A *ᵥ v = 0) : A = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

lemma IsSuppProj.mul_self_right {σ P : Matrix ι ι ℂ} (hσ : σ.IsHermitian) (h : IsSuppProj σ P) :
    σ * P = σ := by
  have := congrArg conjTranspose h.2.2.1
  rwa [conjTranspose_mul, h.1.eq, hσ.eq] at this


/-- A summand of `σ` is absorbed by the support projection of `σ`. -/
lemma supp_absorb {β σ P : Matrix ι ι ℂ} (hβ : β.PosSemidef) (hσβ : (σ - β).PosSemidef)
    (hσ : σ.IsHermitian) (hP : IsSuppProj σ P) : β * P = β ∧ P * β = β := by
  have hσP : σ * P = σ := IsSuppProj.mul_self_right hσ hP
  set Q := 1 - P with hQ
  have hQh : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, hP.1.eq]
  have hσQ : σ * Q = 0 := by rw [hQ, Matrix.mul_sub, Matrix.mul_one, hσP, sub_self]
  have h0 : Qᴴ * σ * Q = 0 := by rw [Matrix.mul_assoc, hσQ, Matrix.mul_zero]
  have h1 := hβ.conjTranspose_mul_mul_same Q
  have h2 := hσβ.conjTranspose_mul_mul_same Q
  have hsum : Qᴴ * β * Q + Qᴴ * (σ - β) * Q = 0 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, h0]
  have ht1 := h1.trace_nonneg
  have ht2 := h2.trace_nonneg
  have htr : (Qᴴ * β * Q).trace = 0 := by
    have := congrArg Matrix.trace hsum
    rw [trace_add, trace_zero] at this
    have hle : (Qᴴ * β * Q).trace ≤ 0 := by
      rw [show (Qᴴ * β * Q).trace = -(Qᴴ * (σ - β) * Q).trace by
        rw [eq_neg_iff_add_eq_zero]; exact this]
      exact neg_nonpos.mpr ht2
    exact le_antisymm hle ht1
  have hz : Qᴴ * β * Q = 0 := h1.trace_eq_zero_iff.mp htr
  have hβQ : β * Q = 0 := mul_eq_zero_of_conj hβ hz
  have hβP : β * P = β := by
    rw [hQ, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hβQ
    exact hβQ.symm
  refine ⟨hβP, ?_⟩
  have := congrArg conjTranspose hβP
  rwa [conjTranspose_mul, hP.1.eq, hβ.1.eq] at this

end Gen

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The message labels `Fin q ≃ X ⊕ Y`. -/
noncomputable def msgEquiv : Fin (Fintype.card X + Fintype.card Y) ≃ X ⊕ Y :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Fintype.equivFin X).symm (Fintype.equivFin Y).symm)

open Classical in
/-- The code operators of the forward direction. -/
noncomputable def betaF (S : Matrix (Fin d) (Fin d) ℂ) (E : X → A → Matrix (Fin d) (Fin d) ℂ)
    (F : Y → B → Matrix (Fin d) (Fin d) ℂ) : X ⊕ Y → (X × A ⊕ Y × B) → Matrix (Fin d) (Fin d) ℂ
  | Sum.inl x, Sum.inl (x', a) => if x' = x then S * E x' a * S else 0
  | Sum.inr y, Sum.inr (y', b) => if y' = y then S * (F y' b)ᵀ * S else 0
  | _, _ => 0

lemma gameAdj_inl_inl (G : Game X Y A B) {x x' : X} {a a' : A} (h : x ≠ x') :
    ¬ Simeq (gameGraph G) (Sum.inl (x, a)) (Sum.inl (x', a')) := by
  unfold Simeq gameGraph
  rintro (h1 | h1)
  · exact h (congrArg Prod.fst (Sum.inl_injective h1))
  · rw [SimpleGraph.fromRel_adj] at h1
    rcases h1.2 with h2 | h2
    · exact h h2.1
    · exact h h2.1.symm

lemma gameAdj_inr_inr (G : Game X Y A B) {y y' : Y} {b b' : B} (h : y ≠ y') :
    ¬ Simeq (gameGraph G) (Sum.inr (y, b)) (Sum.inr (y', b')) := by
  unfold Simeq gameGraph
  rintro (h1 | h1)
  · exact h (congrArg Prod.fst (Sum.inr_injective h1))
  · rw [SimpleGraph.fromRel_adj] at h1
    rcases h1.2 with h2 | h2
    · exact h h2.1
    · exact h h2.1.symm

lemma gameAdj_inl_inr (G : Game X Y A B) {x : X} {a : A} {y : Y} {b : B}
    (h : Simeq (gameGraph G) (Sum.inl (x, a)) (Sum.inr (y, b))) : G.V x y a b = false := by
  unfold Simeq gameGraph at h
  rcases h with h1 | h1
  · exact absurd h1 (by simp)
  · rw [SimpleGraph.fromRel_adj] at h1
    rcases h1.2 with h2 | h2
    · exact h2
    · exact h2.elim

lemma gameAdj_inr_inl (G : Game X Y A B) {x : X} {a : A} {y : Y} {b : B}
    (h : Simeq (gameGraph G) (Sum.inr (y, b)) (Sum.inl (x, a))) : G.V x y a b = false := by
  unfold Simeq gameGraph at h
  rcases h with h1 | h1
  · exact absurd h1 (by simp)
  · rw [SimpleGraph.fromRel_adj] at h1
    rcases h1.2 with h2 | h2
    · exact h2.elim
    · exact h2


/-- The question block of a vertex. -/
def blk : (X × A ⊕ Y × B) → X ⊕ Y := Sum.map Prod.fst Prod.fst

lemma clique_part (G : Game X Y A B) (v w : X × A ⊕ Y × B)
    (h : (msgEquiv.symm (blk v) : Fin (Fintype.card X + Fintype.card Y)) = msgEquiv.symm (blk w))
    (hvw : v ≠ w) : (gameGraph G).Adj v w := by
  have hb : blk v = blk w := msgEquiv.symm.injective h
  unfold gameGraph
  rw [SimpleGraph.fromRel_adj]
  refine ⟨hvw, ?_⟩
  rcases v with ⟨x, a⟩ | ⟨y, b⟩ <;> rcases w with ⟨x', a'⟩ | ⟨y', b'⟩ <;> simp [blk] at hb
  · subst hb
    left
    refine ⟨rfl, fun ha => hvw (by rw [ha])⟩
  · subst hb
    left
    refine ⟨rfl, fun hb' => hvw (by rw [hb'])⟩

lemma sum_block_inl {M : Type} [AddCommMonoid M] (f : X × A ⊕ Y × B → M) (x : X) :
    ∑ v ∈ Finset.univ.filter (fun v => (msgEquiv.symm (blk v) : Fin (Fintype.card X + Fintype.card Y))
        = msgEquiv.symm (Sum.inl x)), f v = ∑ a, f (Sum.inl (x, a)) := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h2 : ∑ p : Y × B, (if (msgEquiv.symm (blk (Sum.inr p : X × A ⊕ Y × B)) :
      Fin (Fintype.card X + Fintype.card Y)) = msgEquiv.symm (Sum.inl x)
      then f (Sum.inr p) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun p _ => ?_)
    rw [if_neg]
    intro h
    have := msgEquiv.symm.injective h
    simp [blk] at this
  rw [h2, add_zero, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [if_pos]; rfl
  · intro x' _ hx'
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [if_neg]
    intro h
    have := msgEquiv.symm.injective h
    simp [blk] at this
    exact hx' this
  · simp

lemma sum_block_inr {M : Type} [AddCommMonoid M] (f : X × A ⊕ Y × B → M) (y : Y) :
    ∑ v ∈ Finset.univ.filter (fun v => (msgEquiv.symm (blk v) : Fin (Fintype.card X + Fintype.card Y))
        = msgEquiv.symm (Sum.inr y)), f v = ∑ b, f (Sum.inr (y, b)) := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type (f := fun p : Y × B => _)]
  have h1 : ∑ p : X × A, (if (msgEquiv.symm (blk (Sum.inl p : X × A ⊕ Y × B)) :
      Fin (Fintype.card X + Fintype.card Y)) = msgEquiv.symm (Sum.inr y)
      then f (Sum.inl p) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun p _ => ?_)
    rw [if_neg]
    intro h
    have := msgEquiv.symm.injective h
    simp [blk] at this
  rw [h1, zero_add, Finset.sum_eq_single y]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [if_pos]; rfl
  · intro y' _ hy'
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [if_neg]
    intro h
    have := msgEquiv.symm.injective h
    simp [blk] at this
    exact hy' this
  · simp



lemma code_le (G : Game X Y A B) {n M : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ)
    (β : Fin M → (X × A ⊕ Y × B) → Matrix (Fin n) (Fin n) ℂ) (h : IsCode (gameGraph G) ρ β) :
    M ≤ Fintype.card X + Fintype.card Y :=
  (RightEntanglement.lemma_5 (gameGraph G) _ (fun v => msgEquiv.symm (blk v))
    (fun v w h hvw => clique_part G v w h hvw) ρ β h).1

lemma alphaStar_eq_iff (G : Game X Y A B) :
    alphaStar (gameGraph G) = Fintype.card X + Fintype.card Y ↔
      ∃ (n : ℕ) (ρ : Matrix (Fin n) (Fin n) ℂ)
        (β : Fin (Fintype.card X + Fintype.card Y) → (X × A ⊕ Y × B) → Matrix (Fin n) (Fin n) ℂ),
        IsCode (gameGraph G) ρ β := by
  set T := {M : ℕ | ∃ (n : ℕ) (ρ : Matrix (Fin n) (Fin n) ℂ)
    (β : Fin M → (X × A ⊕ Y × B) → Matrix (Fin n) (Fin n) ℂ), IsCode (gameGraph G) ρ β} with hT
  have hbdd : BddAbove T := ⟨_, fun M ⟨n, ρ, β, h⟩ => code_le G ρ β h⟩
  have hne : T.Nonempty := by
    refine ⟨0, 1, 1, fun i => Fin.elim0 i, Matrix.PosDef.one, ?_, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    simp
  unfold alphaStar
  rw [← hT]
  constructor
  · intro h
    have := Nat.sSup_mem hne hbdd
    rwa [h] at this
  · intro hq
    exact le_antisymm (csSup_le hne (fun M ⟨n, ρ, β, h⟩ => code_le G ρ β h)) (le_csSup hbdd hq)

lemma alphaStarME_eq_iff (G : Game X Y A B) :
    alphaStarME (gameGraph G) = Fintype.card X + Fintype.card Y ↔
      ∃ (n : ℕ)
        (β : Fin (Fintype.card X + Fintype.card Y) → (X × A ⊕ Y × B) → Matrix (Fin n) (Fin n) ℂ),
        IsCode (gameGraph G) ((n : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) β := by
  set T := {M : ℕ | ∃ (n : ℕ) (β : Fin M → (X × A ⊕ Y × B) → Matrix (Fin n) (Fin n) ℂ),
    IsCode (gameGraph G) ((n : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) β} with hT
  have hbdd : BddAbove T := ⟨_, fun M ⟨n, β, h⟩ => code_le G _ β h⟩
  have hne : T.Nonempty := by
    refine ⟨0, 1, fun i => Fin.elim0 i, ?_, ?_, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · simp only [Nat.cast_one, inv_one, one_smul]; exact Matrix.PosDef.one
    · simp
  unfold alphaStarME
  rw [← hT]
  constructor
  · intro h
    have := Nat.sSup_mem hne hbdd
    rwa [h] at this
  · intro hq
    exact le_antisymm (csSup_le hne (fun M ⟨n, β, h⟩ => code_le G _ β h)) (le_csSup hbdd hq)


lemma code_conj {V : Type} [Fintype V] (H : SimpleGraph V) {M n : ℕ}
    {ρ : Matrix (Fin n) (Fin n) ℂ} {β : Fin M → V → Matrix (Fin n) (Fin n) ℂ}
    (h : IsCode H ρ β) (U : Matrix (Fin n) (Fin n) ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    IsCode H (Uᴴ * ρ * U) (fun i v => Uᴴ * β i v * U) := by
  refine ⟨?_, ?_, fun i v => (h.2.2.1 i v).conjTranspose_mul_mul_same U, fun i => ?_,
    fun i j v w hij hvw => ?_⟩
  · refine h.1.conjTranspose_mul_mul_same (fun v w h0 => ?_)
    have := congrArg (fun z => Uᴴ *ᵥ z) h0
    simpa [Matrix.mulVec_mulVec, hU1] using this
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul, h.2.1]
  · simp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, h.2.2.2.1 i]
  · simp only
    have e : Uᴴ * β i v * U * (Uᴴ * β j w * U) = Uᴴ * (β i v * β j w) * U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]
    rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    exact h.2.2.2.2 i j v w hij hvw

lemma unit_psiD {d : ℕ} (lam : Fin d → ℝ) (hnorm : ∑ r, lam r ^ 2 = 1) : IsUnitVec (psiD lam) := by
  unfold IsUnitVec
  rw [Fintype.sum_prod_type, ← hnorm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · simp [psiD]
  · intro j _ hj; simp [psiD, Ne.symm hj]
  · simp

lemma code_to_strategy (G : Game X Y A B) (hG : G.Valid) [Nonempty A] [Nonempty B] {n : ℕ}
    (ρ : Matrix (Fin n) (Fin n) ℂ)
    (β : Fin (Fintype.card X + Fintype.card Y) → (X × A ⊕ Y × B) → Matrix (Fin n) (Fin n) ℂ)
    (h : IsCode (gameGraph G) ρ β) :
    ∃ (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) X Y A B), winProb G S = 1 := by
  have hρ := h.1
  set U : Matrix (Fin n) (Fin n) ℂ := (hρ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  set μ : Fin n → ℝ := hρ.1.eigenvalues with hμ
  have hspec : ρ = U * diagonal (fun k => ((μ k : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hρ.1.spectral_theorem]
    rfl
  have hU1 : Uᴴ * U = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU2 : U * Uᴴ = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hμpos : ∀ k, 0 < μ k := hρ.eigenvalues_pos
  have hdiag : Uᴴ * ρ * U = diagonal (fun k => ((μ k : ℝ) : ℂ)) := by
    rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
    simp [hU1]
  have hc := code_conj (gameGraph G) h U hU1 hU2
  rw [hdiag] at hc
  have hsum1 : ∑ k, μ k = 1 := by
    have := hc.2.1
    rw [trace_diagonal, ← Complex.ofReal_sum] at this
    exact_mod_cast this
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hsum1
    · exact h0
  set N := Real.sqrt (∑ k, μ k ^ 2) with hN
  have hN0 : 0 < N := Real.sqrt_pos.mpr (Finset.sum_pos (fun k _ => by have := hμpos k; positivity)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
  set lam : Fin n → ℝ := fun k => μ k / N with hlam
  have hlam0 : ∀ k, 0 < lam k := fun k => div_pos (hμpos k) hN0
  have hnorm : ∑ k, lam k ^ 2 = 1 := by
    simp only [hlam, div_pow]
    rw [← Finset.sum_div, hN, Real.sq_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg _))]
    exact div_self (ne_of_gt (Finset.sum_pos (fun k _ => by have := hμpos k; positivity)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩))
  have hred : reducedB (chiD lam) = diagonal (fun k => ((μ k : ℝ) : ℂ)) := by
    rw [reducedB_chiD lam hlam0]
    congr 1; funext k
    congr 1
    simp only [hlam]
    rw [← Finset.sum_div, hsum1]
    field_simp
  have hcode : CodeUsing (gameGraph G) (Fintype.card X + Fintype.card Y) (chiD lam) := by
    refine ⟨fun i v => Uᴴ * β i v * U, ?_⟩
    rw [hred]; exact hc
  obtain ⟨E, F, hE, hF, hw⟩ := (RightEntanglement.theorem_6 G hG n lam hlam0 hnorm).1.2 hcode
  exact ⟨n, n, ⟨psiD lam, unit_psiD lam hnorm, E, hE, F, hF⟩, hw⟩

lemma codeME_to_strategy (G : Game X Y A B) (hG : G.Valid) [Nonempty A] [Nonempty B] {n : ℕ}
    (β : Fin (Fintype.card X + Fintype.card Y) → (X × A ⊕ Y × B) → Matrix (Fin n) (Fin n) ℂ)
    (h : IsCode (gameGraph G) ((n : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) β) :
    ∃ (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) X Y A B), IsMaxEntangled S.ψ ∧ winProb G S = 1 := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have := h.2.1
      simp at this
    · exact h0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set lam : Fin n → ℝ := fun _ => 1 / Real.sqrt n with hlam
  have hlam0 : ∀ k, 0 < lam k := fun k => by simp only [hlam]; positivity
  have hnorm : ∑ k, lam k ^ 2 = 1 := by
    simp only [hlam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      one_pow, Real.sq_sqrt hn'.le]
    field_simp
  have hred : reducedB (chiD lam) = (n : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [reducedB_chiD lam hlam0, ← diagonal_one, ← diagonal_smul]
    congr 1; funext k
    simp only [hlam, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
    rw [show (1 / Real.sqrt n) / (n * (1 / Real.sqrt n)) = 1 / n by field_simp]
    push_cast; ring
  have hcode : CodeUsing (gameGraph G) (Fintype.card X + Fintype.card Y) (chiD lam) :=
    ⟨β, by rw [hred]; exact h⟩
  obtain ⟨E, F, hE, hF, hw⟩ := (RightEntanglement.theorem_6 G hG n lam hlam0 hnorm).1.2 hcode
  refine ⟨n, n, ⟨psiD lam, unit_psiD lam hnorm, E, hE, F, hF⟩, ?_, hw⟩
  show IsMaxEntangled (psiD lam)
  unfold IsMaxEntangled
  rw [reducedA_diag lam (psiD lam) (coeff_psiD lam), maxEnt_diag _ (fun r => by have := hlam0 r; positivity)]
  intro r
  simp only [hlam, div_pow, one_pow, Real.sq_sqrt hn'.le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp


section General

variable {dA dB : ℕ}

lemma corr_gen (ψ : Fin dA × Fin dB → ℂ) (E : Matrix (Fin dA) (Fin dA) ℂ)
    (F : Matrix (Fin dB) (Fin dB) ℂ) :
    corr ψ E F = ((coeffMat ψ)ᴴ * E * coeffMat ψ * Fᵀ).trace.re := by
  unfold corr
  congr 1
  have hL : star ψ ⬝ᵥ ((E ⊗ₖ F) *ᵥ ψ) =
      ∑ i, ∑ j, ∑ k, ∑ l, star (ψ (i, j)) * E i k * F j l * ψ (k, l) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Pi.star_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))))
    ring
  have hR : ((coeffMat ψ)ᴴ * E * coeffMat ψ * Fᵀ).trace =
      ∑ j, ∑ l, ∑ k, ∑ i, star (ψ (i, j)) * E i k * F j l * ψ (k, l) := by
    simp only [trace, diag, mul_apply, conjTranspose_apply, transpose_apply, coeffMat,
      Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ =>
      Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))))
    ring
  rw [hL, hR]
  -- reorder the sums
  calc ∑ i, ∑ j, ∑ k, ∑ l, star (ψ (i, j)) * E i k * F j l * ψ (k, l)
      = ∑ j, ∑ i, ∑ k, ∑ l, star (ψ (i, j)) * E i k * F j l * ψ (k, l) := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ l, ∑ k, star (ψ (i, j)) * E i k * F j l * ψ (k, l) := by
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
    _ = ∑ j, ∑ l, ∑ i, ∑ k, star (ψ (i, j)) * E i k * F j l * ψ (k, l) := by
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
    _ = ∑ j, ∑ l, ∑ k, ∑ i, star (ψ (i, j)) * E i k * F j l * ψ (k, l) := by
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => Finset.sum_comm))

lemma losing_zero_gen (G : Game X Y A B) (hG : G.Valid) (S : Strategy (Fin dA) (Fin dB) X Y A B)
    (hwin : winProb G S = 1) (x : X) (y : Y) (a : A) (b : B) (hl : G.V x y a b = false) :
    ((coeffMat S.ψ)ᴴ * S.E x a * coeffMat S.ψ * (S.F y b)ᵀ).trace = 0 := by
  set Ψ := coeffMat S.ψ
  have hpsd : ∀ x y a b, 0 ≤ (Ψᴴ * S.E x a * Ψ * (S.F y b)ᵀ).trace := by
    intro x y a b
    exact tr_psd_nonneg (((S.E_povm x).1 a).conjTranspose_mul_mul_same Ψ) ((S.F_povm y).1 b).transpose
  have hc0 : ∀ x y a b, 0 ≤ corr S.ψ (S.E x a) (S.F y b) := by
    intro x y a b; rw [corr_gen]; exact (Complex.nonneg_iff.mp (hpsd x y a b)).1
  have hsum : ∀ x y, ∑ a, ∑ b, corr S.ψ (S.E x a) (S.F y b) = 1 := by
    intro x y
    simp only [corr_gen, ← Complex.re_sum, ← trace_sum, ← Finset.mul_sum,
      ← transpose_sum, (S.F_povm y).2, transpose_one, Matrix.mul_one]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, (S.E_povm x).2, Matrix.mul_one]
    have hu := S.ψ_unit
    unfold IsUnitVec at hu
    rw [← hu, Fintype.sum_prod_type]
    simp only [trace, diag, mul_apply, conjTranspose_apply, coeffMat, Matrix.of_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_pow]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hwinxy : ∀ x y, ∑ a, ∑ b, (if G.V x y a b then corr S.ψ (S.E x a) (S.F y b) else 0) = 1 := by
    have hle : ∀ x y, ∑ a, ∑ b, (if G.V x y a b then corr S.ψ (S.E x a) (S.F y b) else 0) ≤ 1 := by
      intro x y
      rw [← hsum x y]
      refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
      split_ifs
      · exact le_refl _
      · exact hc0 x y a b
    have htot : ∑ x, ∑ y, G.π x y *
        (1 - ∑ a, ∑ b, (if G.V x y a b then corr S.ψ (S.E x a) (S.F y b) else 0)) = 0 := by
      have : ∑ x, ∑ y, G.π x y * (1 - ∑ a, ∑ b, (if G.V x y a b then
          corr S.ψ (S.E x a) (S.F y b) else 0)) = (∑ x, ∑ y, G.π x y) - winProb G S := by
        unfold winProb winProbOf
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [this, hG.2, hwin, sub_self]
    have hnn : ∀ x y, 0 ≤ G.π x y *
        (1 - ∑ a, ∑ b, (if G.V x y a b then corr S.ψ (S.E x a) (S.F y b) else 0)) :=
      fun x y => mul_nonneg (hG.1 x y).le (by linarith [hle x y])
    intro x y
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => hnn x y))).mp
      htot x (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn x y)).mp h1 y (Finset.mem_univ _)
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (hG.1 x y).ne'
    · linarith
  have hcorr : corr S.ψ (S.E x a) (S.F y b) = 0 := by
    have h1 : ∑ a, ∑ b, (if G.V x y a b then 0 else corr S.ψ (S.E x a) (S.F y b)) = 0 := by
      have : ∑ a, ∑ b, (if G.V x y a b then 0 else corr S.ψ (S.E x a) (S.F y b)) =
          ∑ a, ∑ b, corr S.ψ (S.E x a) (S.F y b) -
            ∑ a, ∑ b, (if G.V x y a b then corr S.ψ (S.E x a) (S.F y b) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        split_ifs <;> ring
      rw [this, hsum, hwinxy, sub_self]
    have hnn : ∀ a b, 0 ≤ (if G.V x y a b then 0 else corr S.ψ (S.E x a) (S.F y b)) := by
      intro a b; split_ifs
      · exact le_refl _
      · exact hc0 x y a b
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hnn a b))).mp
      h1 a (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnn a b)).mp h2 b (Finset.mem_univ _)
    rwa [hl] at h3
  rw [corr_gen] at hcorr
  have := Complex.nonneg_iff.mp (hpsd x y a b)
  apply Complex.ext
  · rw [hcorr]; simp
  · rw [← this.2]; simp

end General

section Spec

variable {m : ℕ} {T : Matrix (Fin m) (Fin m) ℂ} (hT : T.IsHermitian)

/-- Spectral function calculus `f(T) = U diag(f(t)) U†`. -/
noncomputable def fT (f : ℝ → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
    diagonal (fun k => ((f (hT.eigenvalues k) : ℝ) : ℂ)) *
    (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ

lemma eU1 : (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ *
    (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _

lemma eU2 : (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
    (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _

lemma fT_mul (f g : ℝ → ℝ) : fT hT f * fT hT g = fT hT (fun s => f s * g s) := by
  unfold fT
  have : ∀ (U D1 D2 : Matrix (Fin m) (Fin m) ℂ), Uᴴ * U = 1 →
      U * D1 * Uᴴ * (U * D2 * Uᴴ) = U * (D1 * D2) * Uᴴ := by
    intro U D1 D2 h
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, h, Matrix.one_mul]
  rw [this _ _ _ (eU1 hT), diagonal_mul_diagonal]
  congr 2; funext k; push_cast; ring

lemma fT_congr {f g : ℝ → ℝ} (h : ∀ k, f (hT.eigenvalues k) = g (hT.eigenvalues k)) :
    fT hT f = fT hT g := by
  unfold fT
  rw [show (fun k => ((f (hT.eigenvalues k) : ℝ) : ℂ)) = (fun k => ((g (hT.eigenvalues k) : ℝ) : ℂ))
    from funext (fun k => by rw [h k])]

lemma fT_herm (f : ℝ → ℝ) : (fT hT f).IsHermitian := by
  unfold fT IsHermitian
  have hD : (diagonal (fun k => ((f (hT.eigenvalues k) : ℝ) : ℂ)))ᴴ =
      diagonal (fun k => ((f (hT.eigenvalues k) : ℝ) : ℂ)) := by
    rw [diagonal_conjTranspose]; congr 1; funext k; simp
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD, Matrix.mul_assoc]

lemma fT_psd {f : ℝ → ℝ} (h : ∀ k, 0 ≤ f (hT.eigenvalues k)) : (fT hT f).PosSemidef := by
  unfold fT
  have hd : (diagonal (fun k => ((f (hT.eigenvalues k) : ℝ) : ℂ))).PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr (fun k => ?_)
    exact_mod_cast h k
  have := hd.conjTranspose_mul_mul_same (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ
  rwa [conjTranspose_conjTranspose] at this

lemma fT_id : fT hT (fun s => s) = T := by
  unfold fT
  conv_rhs => rw [hT.spectral_theorem]
  rfl

lemma fT_one : fT hT (fun _ => 1) = 1 := by
  unfold fT
  simp only [Complex.ofReal_one, diagonal_one, Matrix.mul_one]
  exact eU2 hT

lemma fT_smul (f : ℝ → ℝ) (c : ℝ) : fT hT (fun s => c * f s) = (c : ℂ) • fT hT f := by
  unfold fT
  rw [show (diagonal (fun k => (((fun s => c * f s) (hT.eigenvalues k) : ℝ) : ℂ))) =
      (c : ℂ) • diagonal (fun k => ((f (hT.eigenvalues k) : ℝ) : ℂ)) by
    rw [← diagonal_smul]; congr 1; funext k; simp]
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The support projection of `T`. -/
noncomputable def indf : ℝ → ℝ := fun s => if s = 0 then 0 else 1

lemma suppProj_fT : IsSuppProj T (fT hT indf) := by
  refine ⟨fT_herm hT _, ?_, ?_, ?_⟩
  · rw [fT_mul]; apply fT_congr; intro k; unfold indf; split_ifs <;> simp
  · have e : fT hT indf * fT hT (fun s => s) = fT hT (fun s => s) := by
      rw [fT_mul]; apply fT_congr; intro k; unfold indf; split_ifs with h <;> simp [h]
    rw [fT_id hT] at e
    exact e
  · intro v hv
    have e : fT hT indf = fT hT (fun s => if s = 0 then 0 else 1 / s) * fT hT (fun s => s) := by
      rw [fT_mul]; apply fT_congr; intro k; unfold indf; split_ifs with h
      · simp
      · field_simp
    rw [fT_id hT] at e
    rw [e, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]


/-- The nonzero part of the spectrum. -/
abbrev Jset := {k : Fin m // hT.eigenvalues k ≠ 0}

noncomputable def emb (j : Fin (Fintype.card (Jset hT))) : Fin m :=
  ((Fintype.equivFin (Jset hT)).symm j).1

lemma emb_inj : Function.Injective (emb hT) := by
  intro j j' h
  unfold emb at h
  exact (Fintype.equivFin (Jset hT)).symm.injective (Subtype.ext h)

lemma emb_ne (j : Fin (Fintype.card (Jset hT))) : hT.eigenvalues (emb hT j) ≠ 0 :=
  ((Fintype.equivFin (Jset hT)).symm j).2

lemma sum_emb {M : Type} [AddCommMonoid M] (F : Fin m → M) :
    ∑ j, F (emb hT j) = ∑ k, if hT.eigenvalues k = 0 then 0 else F k := by
  unfold emb
  rw [Equiv.sum_comp (Fintype.equivFin (Jset hT)).symm (fun k : Jset hT => F k.1)]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun k => hT.eigenvalues k ≠ 0)) (fun x => by simp) F]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases h : hT.eigenvalues k = 0
  · rw [if_neg (not_not.mpr h), if_pos h]
  · rw [if_pos h, if_neg h]

/-- The compression isometry onto the support. -/
noncomputable def Wc : Matrix (Fin m) (Fin (Fintype.card (Jset hT))) ℂ :=
  fun a j => (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) a (emb hT j)

lemma Wc_fT (f : ℝ → ℝ) : (Wc hT)ᴴ * fT hT f * Wc hT =
    diagonal (fun j => ((f (hT.eigenvalues (emb hT j)) : ℝ) : ℂ)) := by
  set U := (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  have hsel : (Wc hT)ᴴ * U = Matrix.of (fun j k => if emb hT j = k then (1 : ℂ) else 0) := by
    have h1 := eU1 hT
    ext j k
    have := congrFun (congrFun h1 (emb hT j)) k
    rw [Matrix.one_apply] at this
    rw [Matrix.of_apply, ← this]
    simp only [mul_apply, conjTranspose_apply, Wc]
    rfl
  have hsel' : Uᴴ * Wc hT = Matrix.of (fun k j => if emb hT j = k then (1 : ℂ) else 0) := by
    have := congrArg conjTranspose hsel
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at this
    rw [this]
    ext k j
    simp only [conjTranspose_apply, Matrix.of_apply]
    split_ifs <;> simp
  unfold fT
  rw [show (Wc hT)ᴴ * (U * diagonal (fun k => ((f (hT.eigenvalues k) : ℝ) : ℂ)) * Uᴴ) * Wc hT =
      ((Wc hT)ᴴ * U) * diagonal (fun k => ((f (hT.eigenvalues k) : ℝ) : ℂ)) * (Uᴴ * Wc hT) by
    simp only [Matrix.mul_assoc], hsel, hsel']
  ext j j'
  simp only [mul_apply, Matrix.of_apply, diagonal_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, one_mul]
  rw [Finset.sum_eq_single (emb hT j')]
  · by_cases h : j = j'
    · subst h; simp
    · have : emb hT j ≠ emb hT j' := fun e => h (emb_inj hT e)
      simp [this, h]
  · intro k _ hk; simp [Ne.symm hk]
  · simp

lemma Wc_one : (Wc hT)ᴴ * Wc hT = 1 := by
  have := Wc_fT hT (fun _ => 1)
  rw [fT_one, Matrix.mul_one] at this
  rw [this]
  simp

lemma Wc_WcT : Wc hT * (Wc hT)ᴴ = fT hT indf := by
  ext a b
  simp only [mul_apply, conjTranspose_apply, Wc, fT, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [sum_emb hT (fun k => (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) a k *
    star ((hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) b k))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold indf
  by_cases h : hT.eigenvalues k = 0
  · simp [h]
  · simp [h]

end Spec


section Build

variable {dA dB : ℕ}

noncomputable def gq : ℝ → ℝ := fun s => if s = 0 then 0 else 1 / Real.sqrt (Real.sqrt s)
noncomputable def hq : ℝ → ℝ := fun s => Real.sqrt (Real.sqrt s)

open Classical in
noncomputable def bpre {T : Matrix (Fin dB) (Fin dB) ℂ} (hT : T.IsHermitian) (c : ℝ)
    (Ψ : Matrix (Fin dA) (Fin dB) ℂ) (E : X → A → Matrix (Fin dA) (Fin dA) ℂ)
    (F : Y → B → Matrix (Fin dB) (Fin dB) ℂ) :
    X ⊕ Y → (X × A ⊕ Y × B) → Matrix (Fin dB) (Fin dB) ℂ
  | Sum.inl x, Sum.inl (x', a) =>
      if x' = x then ((1 / c : ℝ) : ℂ) • (fT hT gq * (Ψᴴ * E x' a * Ψ) * fT hT gq) else 0
  | Sum.inr y, Sum.inr (y', b) =>
      if y' = y then ((1 / c : ℝ) : ℂ) • (fT hT hq * (F y' b)ᵀ * fT hT hq) else 0
  | _, _ => 0

lemma strategy_to_code (G : Game X Y A B) (hG : G.Valid) (S : Strategy (Fin dA) (Fin dB) X Y A B)
    (hwin : winProb G S = 1) :
    ∃ (n : ℕ) (ρ : Matrix (Fin n) (Fin n) ℂ)
      (β : Fin (Fintype.card X + Fintype.card Y) → (X × A ⊕ Y × B) → Matrix (Fin n) (Fin n) ℂ),
      IsCode (gameGraph G) ρ β ∧ (IsMaxEntangled S.ψ → ρ = (n : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  classical
  set Ψ := coeffMat S.ψ with hΨ
  have hTpsd := posSemidef_conjTranspose_mul_self Ψ
  set T := Ψᴴ * Ψ with hTdef
  have hT : T.IsHermitian := hTpsd.1
  set t := hT.eigenvalues with htdef
  have ht0 : ∀ k, 0 ≤ t k := hTpsd.eigenvalues_nonneg
  -- `Tr T = 1`
  have htr : ∑ k, t k = 1 := by
    have h1 : T.trace = ∑ k, ((t k : ℝ) : ℂ) := hT.trace_eq_sum_eigenvalues
    have h2 : T.trace = 1 := by
      have hu := S.ψ_unit
      unfold IsUnitVec at hu
      rw [Fintype.sum_prod_type] at hu
      rw [hTdef]
      simp only [trace, diag, mul_apply, conjTranspose_apply, hΨ, coeffMat, Matrix.of_apply]
      rw [Finset.sum_comm]
      have : ∀ i j, star (S.ψ (i, j)) * S.ψ (i, j) = ((‖S.ψ (i, j)‖ ^ 2 : ℝ) : ℂ) := by
        intro i j
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [this]
      exact_mod_cast hu
    rw [h1] at h2
    exact_mod_cast h2
  set c := ∑ k, Real.sqrt (t k) with hcdef
  have hc0 : 0 < c := by
    obtain ⟨k, hk⟩ : ∃ k, 0 < t k := by
      by_contra hne
      push_neg at hne
      have : ∑ k, t k ≤ 0 := Finset.sum_nonpos (fun k _ => hne k)
      linarith
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr hk)
      (Finset.single_le_sum (fun k _ => Real.sqrt_nonneg (t k)) (Finset.mem_univ k))
  -- spectral identities
  have hP := suppProj_fT hT
  have hgg' : fT hT gq * fT hT (fun s => s) * fT hT gq = fT hT Real.sqrt := by
    rw [fT_mul, fT_mul]
    apply fT_congr; intro k
    unfold gq
    by_cases h : t k = 0
    · simp [htdef] at h ⊢; simp [h]
    · have hpos : 0 < t k := lt_of_le_of_ne (ht0 k) (Ne.symm h)
      simp only [htdef] at h ⊢
      rw [if_neg h]
      have h1 : Real.sqrt (Real.sqrt (hT.eigenvalues k)) ^ 2 = Real.sqrt (hT.eigenvalues k) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (hT.eigenvalues k) ^ 2 = hT.eigenvalues k := Real.sq_sqrt (ht0 k)
      have h3 : 0 < Real.sqrt (Real.sqrt (hT.eigenvalues k)) :=
        Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hpos)
      field_simp
      nlinarith [h1, h2]
  have hgg : fT hT gq * T * fT hT gq = fT hT Real.sqrt := by
    rw [fT_id hT] at hgg'; exact hgg'
  have hhh : fT hT hq * fT hT hq = fT hT Real.sqrt := by
    rw [fT_mul]; apply fT_congr; intro k
    unfold hq
    exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hgPh : fT hT gq * fT hT indf * fT hT hq = fT hT indf := by
    rw [fT_mul, fT_mul]; apply fT_congr; intro k
    unfold gq hq indf
    by_cases h : t k = 0
    · simp [htdef] at h ⊢; simp [h]
    · simp only [htdef] at h ⊢
      have hpos : 0 < t k := lt_of_le_of_ne (ht0 k) (Ne.symm h)
      have h3 : 0 < Real.sqrt (Real.sqrt (hT.eigenvalues k)) :=
        Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hpos)
      rw [if_neg h, if_neg h]
      field_simp
  have hhPg : fT hT hq * fT hT indf * fT hT gq = fT hT indf := by
    rw [fT_mul, fT_mul]; apply fT_congr; intro k
    unfold gq hq indf
    by_cases h : t k = 0
    · simp [htdef] at h ⊢; simp [h]
    · simp only [htdef] at h ⊢
      have hpos : 0 < t k := lt_of_le_of_ne (ht0 k) (Ne.symm h)
      have h3 : 0 < Real.sqrt (Real.sqrt (hT.eigenvalues k)) :=
        Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hpos)
      rw [if_neg h, if_neg h]
      field_simp
  -- Alice's operators are absorbed by the support projection
  have habs : ∀ x a, fT hT indf * (Ψᴴ * S.E x a * Ψ) * fT hT indf = Ψᴴ * S.E x a * Ψ := by
    intro x a
    have hα : (Ψᴴ * S.E x a * Ψ).PosSemidef := ((S.E_povm x).1 a).conjTranspose_mul_mul_same Ψ
    have hle : (T - Ψᴴ * S.E x a * Ψ).PosSemidef := by
      have h1 : (1 - S.E x a) = ∑ a' ∈ Finset.univ.erase a, S.E x a' := by
        rw [← (S.E_povm x).2, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]; abel
      have h2 : (1 - S.E x a).PosSemidef := by
        rw [h1]; exact Matrix.posSemidef_sum _ (fun a' _ => (S.E_povm x).1 a')
      have := h2.conjTranspose_mul_mul_same Ψ
      rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at this
    have hab := supp_absorb hα hle hT hP
    rw [hab.2, hab.1]
  set n := Fintype.card (Jset hT)
  set ρ' : Matrix (Fin n) (Fin n) ℂ := ((1 / c : ℝ) : ℂ) • diagonal (fun j =>
    ((Real.sqrt (t (emb hT j)) : ℝ) : ℂ)) with hρ'def
  have hρ'W : (Wc hT)ᴴ * (((1 / c : ℝ) : ℂ) • fT hT Real.sqrt) * (Wc hT) = ρ' := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Wc_fT]
  refine ⟨n, ρ', fun i v => (Wc hT)ᴴ * bpre hT c Ψ S.E S.F (msgEquiv i) v * (Wc hT), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- positivity
    rw [hρ'def, ← diagonal_smul]
    refine Matrix.posDef_diagonal_iff.mpr (fun j => ?_)
    have hpos : 0 < t (emb hT j) := lt_of_le_of_ne (ht0 _) (Ne.symm (emb_ne hT j))
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Complex.ofReal_mul]
    exact_mod_cast mul_pos (by positivity) (Real.sqrt_pos.mpr hpos)
  · -- trace one
    rw [hρ'def, trace_smul, trace_diagonal, sum_emb hT (fun k => ((Real.sqrt (t k) : ℝ) : ℂ))]
    have : ∑ k, (if t k = 0 then (0 : ℂ) else ((Real.sqrt (t k) : ℝ) : ℂ)) = ((c : ℝ) : ℂ) := by
      rw [hcdef]; push_cast
      refine Finset.sum_congr rfl (fun k _ => ?_)
      split_ifs with h
      · simp [h]
      · rfl
    rw [this, smul_eq_mul, ← Complex.ofReal_mul, one_div, inv_mul_cancel₀ hc0.ne', Complex.ofReal_one]
  · -- positive semidefinite
    intro i v
    show ((Wc hT)ᴴ * bpre hT c Ψ S.E S.F (msgEquiv i) v * (Wc hT)).PosSemidef
    apply Matrix.PosSemidef.conjTranspose_mul_mul_same
    generalize msgEquiv i = m
    have hc' : (0 : ℂ) ≤ ((1 / c : ℝ) : ℂ) := by exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / c)
    rcases m with x | y <;> rcases v with ⟨x', a⟩ | ⟨y', b⟩ <;> simp only [bpre]
    · split_ifs
      · refine Matrix.PosSemidef.smul ?_ hc'
        have := (((S.E_povm x').1 a).conjTranspose_mul_mul_same Ψ).conjTranspose_mul_mul_same
          (fT hT gq)
        rwa [(fT_herm hT gq).eq] at this
      · exact Matrix.PosSemidef.zero
    · exact Matrix.PosSemidef.zero
    · exact Matrix.PosSemidef.zero
    · split_ifs
      · refine Matrix.PosSemidef.smul ?_ hc'
        have := ((S.F_povm y').1 b).transpose.conjTranspose_mul_mul_same (fT hT hq)
        rwa [(fT_herm hT hq).eq] at this
      · exact Matrix.PosSemidef.zero
  · -- sums
    intro i
    show ∑ v, (Wc hT)ᴴ * bpre hT c Ψ S.E S.F (msgEquiv i) v * (Wc hT) = ρ'
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← hρ'W]
    congr 2
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    generalize msgEquiv i = m
    rcases m with x | y
    · simp only [bpre, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single x]
      · simp only [if_true]
        rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul,
          ← Matrix.mul_sum, (S.E_povm x).2, Matrix.mul_one, ← hTdef, hgg]
      · intro x' _ hx'; simp [hx']
      · simp
    · simp only [bpre, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single y]
      · simp only [if_true]
        rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ← transpose_sum, (S.F_povm y).2,
          transpose_one, Matrix.mul_one, hhh]
      · intro y' _ hy'; simp [hy']
      · simp
  · -- orthogonality
    intro i j v w hij hvw
    have hne : msgEquiv i ≠ msgEquiv j := fun h => hij (msgEquiv.injective h)
    show ((Wc hT)ᴴ * bpre hT c Ψ S.E S.F (msgEquiv i) v * (Wc hT) *
      ((Wc hT)ᴴ * bpre hT c Ψ S.E S.F (msgEquiv j) w * (Wc hT))).trace = 0
    have hWW : (Wc hT) * (Wc hT)ᴴ = fT hT indf := Wc_WcT hT
    have hcyc : ∀ M1 M2 : Matrix (Fin dB) (Fin dB) ℂ, ((Wc hT)ᴴ * M1 * (Wc hT) * ((Wc hT)ᴴ * M2 * (Wc hT))).trace =
        (M1 * fT hT indf * M2 * fT hT indf).trace := by
      intro M1 M2
      rw [show (Wc hT)ᴴ * M1 * (Wc hT) * ((Wc hT)ᴴ * M2 * (Wc hT)) = (Wc hT)ᴴ * (M1 * ((Wc hT) * (Wc hT)ᴴ) * M2 * (Wc hT)) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
        show M1 * ((Wc hT) * (Wc hT)ᴴ) * M2 * (Wc hT) * (Wc hT)ᴴ = M1 * ((Wc hT) * (Wc hT)ᴴ) * M2 * ((Wc hT) * (Wc hT)ᴴ) by
          simp only [Matrix.mul_assoc], hWW]
    have hswap : ∀ M1 M2 Q : Matrix (Fin dB) (Fin dB) ℂ,
        (M1 * Q * M2 * Q).trace = (M2 * Q * M1 * Q).trace := by
      intro M1 M2 Q
      rw [show M1 * Q * M2 * Q = (M1 * Q) * (M2 * Q) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc]
    have hkey : ∀ x y a b, G.V x y a b = false →
        ((((1 / c : ℝ) : ℂ) • (fT hT gq * (Ψᴴ * S.E x a * Ψ) * fT hT gq)) * fT hT indf *
          (((1 / c : ℝ) : ℂ) • (fT hT hq * (S.F y b)ᵀ * fT hT hq)) * fT hT indf).trace = 0 := by
      intro x y a b hl
      have h0 := losing_zero_gen G hG S hwin x y a b hl
      simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
      have : (fT hT gq * (Ψᴴ * S.E x a * Ψ) * fT hT gq * fT hT indf *
          (fT hT hq * (S.F y b)ᵀ * fT hT hq) * fT hT indf).trace =
          (Ψᴴ * S.E x a * Ψ * (S.F y b)ᵀ).trace := by
        calc (fT hT gq * (Ψᴴ * S.E x a * Ψ) * fT hT gq * fT hT indf *
              (fT hT hq * (S.F y b)ᵀ * fT hT hq) * fT hT indf).trace
            = ((Ψᴴ * S.E x a * Ψ) * (fT hT gq * fT hT indf * fT hT hq) * (S.F y b)ᵀ *
                (fT hT hq * fT hT indf * fT hT gq)).trace := by
              rw [show fT hT gq * (Ψᴴ * S.E x a * Ψ) * fT hT gq * fT hT indf *
                (fT hT hq * (S.F y b)ᵀ * fT hT hq) * fT hT indf =
                fT hT gq * ((Ψᴴ * S.E x a * Ψ) * (fT hT gq * fT hT indf * fT hT hq) * (S.F y b)ᵀ *
                (fT hT hq * fT hT indf)) by simp only [Matrix.mul_assoc]]
              rw [Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
          _ = ((Ψᴴ * S.E x a * Ψ) * fT hT indf * (S.F y b)ᵀ * fT hT indf).trace := by
              rw [hgPh, hhPg]
          _ = ((fT hT indf * (Ψᴴ * S.E x a * Ψ) * fT hT indf) * (S.F y b)ᵀ).trace := by
              rw [Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
          _ = (Ψᴴ * S.E x a * Ψ * (S.F y b)ᵀ).trace := by rw [habs]
      rw [this, h0]; simp
    generalize msgEquiv i = m1 at hne ⊢
    generalize msgEquiv j = m2 at hne ⊢
    rcases m1 with x | y <;> rcases m2 with x2 | y2 <;>
      rcases v with ⟨x', a⟩ | ⟨y', b⟩ <;> rcases w with ⟨x'', a'⟩ | ⟨y'', b'⟩ <;>
      simp only [bpre, Matrix.zero_mul, Matrix.mul_zero, trace_zero]
    · split_ifs with h1 h2
      · subst h1; subst h2
        exact absurd hvw (gameAdj_inl_inl G (fun h => hne (by rw [h])))
      all_goals simp
    · split_ifs with h1 h2
      · exact hkey x' y'' a b' (gameAdj_inl_inr G hvw)
      all_goals simp
    · split_ifs with h1 h2
      · rw [hswap]
        exact hkey x'' y' a' b (gameAdj_inr_inl G hvw)
      all_goals simp
    · split_ifs with h1 h2
      · subst h1; subst h2
        exact absurd hvw (gameAdj_inr_inr G (fun h => hne (by rw [h])))
      all_goals simp
  · -- maximal entanglement
    intro hME
    unfold IsMaxEntangled reducedA at hME
    rw [← hΨ] at hME
    set R := Ψ * Ψᴴ with hRdef
    set κ := (R * R).trace with hκ
    have hT3 : T * T * T = κ • (T * T) := by
      calc T * T * T = Ψᴴ * (R * R) * Ψ := by simp only [hTdef, hRdef, Matrix.mul_assoc]
        _ = κ • (Ψᴴ * R * Ψ) := by rw [hME, Matrix.mul_smul, Matrix.smul_mul]
        _ = κ • (T * T) := by simp only [hTdef, hRdef, Matrix.mul_assoc]
    have e1 : fT hT (fun s => s) * fT hT (fun s => s) * fT hT (fun s => s) =
        fT hT (fun s => s * s * s) := by rw [fT_mul, fT_mul]
    have e2 : fT hT (fun s => s) * fT hT (fun s => s) = fT hT (fun s => s * s) := by rw [fT_mul]
    rw [fT_id hT] at e1 e2
    rw [e1, e2] at hT3
    -- read off the eigenvalues
    have hdiag : ∀ f : ℝ → ℝ, (hT.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)ᴴ * fT hT f *
        (hT.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ) =
        diagonal (fun k => ((f (hT.eigenvalues k) : ℝ) : ℂ)) := by
      intro f
      unfold fT
      rw [show (hT.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)ᴴ *
          ((hT.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ) *
            diagonal (fun k => ((f (hT.eigenvalues k) : ℝ) : ℂ)) *
            (hT.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)ᴴ) *
          (hT.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ) =
          ((hT.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)ᴴ *
            (hT.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)) *
            diagonal (fun k => ((f (hT.eigenvalues k) : ℝ) : ℂ)) *
          ((hT.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)ᴴ *
            (hT.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)) by simp only [Matrix.mul_assoc]]
      rw [eU1 hT, Matrix.one_mul, Matrix.mul_one]
    have hk : ∀ k, ((t k * t k * t k : ℝ) : ℂ) = κ * ((t k * t k : ℝ) : ℂ) := by
      intro k
      have := congrArg (fun M => (hT.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)ᴴ * M *
        (hT.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ)) hT3
      simp only [Matrix.mul_smul, Matrix.smul_mul] at this
      rw [hdiag, hdiag] at this
      have := congrFun (congrFun this k) k
      simpa [diagonal_apply] using this
    have hval : ∀ k, t k ≠ 0 → t k = κ.re := by
      intro k hne
      have h1 := hk k
      have h2 : ((t k : ℝ) : ℂ) = κ := by
        have hne' : ((t k * t k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hne hne
        have : ((t k : ℝ) : ℂ) * ((t k * t k : ℝ) : ℂ) = κ * ((t k * t k : ℝ) : ℂ) := by
          rw [← h1]; push_cast; ring
        exact mul_right_cancel₀ hne' this
      rw [← h2, Complex.ofReal_re]
    set τ := κ.re
    have hτ : ∀ j, t (emb hT j) = τ := fun j => hval _ (emb_ne hT j)
    have hcn : c = n * Real.sqrt τ := by
      have := sum_emb hT (fun k => Real.sqrt (t k))
      simp only [hτ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      rw [hcdef, this]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      split_ifs with h
      · have h' : t k = 0 := h
        rw [h', Real.sqrt_zero]
      · rfl
    have hτ0 : 0 < Real.sqrt τ := by
      have hn0 : (0 : ℝ) < n := by
        by_contra hle
        push_neg at hle
        have : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg n)
        rw [hcn, this, zero_mul] at hc0
        exact lt_irrefl 0 hc0
      have := hc0
      rw [hcn] at this
      exact pos_of_mul_pos_right this hn0.le
    rw [hρ'def, ← diagonal_one, ← diagonal_smul, ← diagonal_smul]
    congr 1; funext j
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, hτ, hcn]
    have hn0 : (n : ℝ) ≠ 0 := by
      intro h; rw [hcn, h, zero_mul] at hc0; exact lt_irrefl 0 hc0
    rw [← Complex.ofReal_mul]
    rw [show 1 / (n * Real.sqrt τ) * Real.sqrt τ = (n : ℝ)⁻¹ by field_simp]
    push_cast; rfl

end Build

end RE7

open RE7 in
/-- Corollary 7 (optimal transmission and perfect play), arXiv:2610.06512v1, p. 15. For every game
`G` (nonempty finite question sets, nonempty answer sets, full-support distribution) and
`q = |X| + |Y|`: `α*(Γ_G) = q` iff `G` has a perfect finite-dimensional strategy, and
`α*_ME(Γ_G) = q` iff `G` has a perfect finite-dimensional maximally entangled strategy. -/
theorem solution {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : Game X Y A B) (hG : G.Valid) :
    (alphaStar (gameGraph G) = Fintype.card X + Fintype.card Y ↔
        ∃ (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) X Y A B), winProb G S = 1) ∧
      (alphaStarME (gameGraph G) = Fintype.card X + Fintype.card Y ↔
        ∃ (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) X Y A B),
          IsMaxEntangled S.ψ ∧ winProb G S = 1) := by
  constructor
  · rw [alphaStar_eq_iff]
    constructor
    · rintro ⟨n, ρ, β, h⟩
      exact code_to_strategy G hG ρ β h
    · rintro ⟨dA, dB, S, hS⟩
      obtain ⟨n, ρ, β, h, -⟩ := strategy_to_code G hG S hS
      exact ⟨n, ρ, β, h⟩
  · rw [alphaStarME_eq_iff]
    constructor
    · rintro ⟨n, β, h⟩
      exact codeME_to_strategy G hG β h
    · rintro ⟨dA, dB, S, hME, hS⟩
      obtain ⟨n, ρ, β, h, hρ⟩ := strategy_to_code G hG S hS
      exact ⟨n, β, (hρ hME) ▸ h⟩
