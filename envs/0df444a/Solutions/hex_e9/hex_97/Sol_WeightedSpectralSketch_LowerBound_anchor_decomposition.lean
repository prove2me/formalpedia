-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.anchor_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:42:06.419468+00:00
-- url     : https://prove2.me/submissions/ddc25ef6-e38a-40b5-a065-54186b7a8704

import Mathlib
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_cf.hex_84.Def_WeightedSpectralSketch_LowerBound_Anchor
import Theorems.hex_00.hex_c5.Thm_WeightedSpectralSketch_LowerBound_lev_le_one_iff
import Theorems.hex_a3.hex_bb.Thm_WeightedSpectralSketch_LowerBound_lev_attained

open Matrix
open scoped ENNReal

namespace WeightedSpectralSketch.LowerBound.DECAux


theorem gram_qf {N : ℕ} {ι : Type*} [Fintype ι] (S : Matrix (Fin N) ι ℝ) (x : Fin N → ℝ) :
    x ⬝ᵥ ((S * Sᴴ) *ᵥ x) = ∑ w, (∑ r, S r w * x r) ^ 2 := by
  simp only [dotProduct, mulVec, mul_apply, conjTranspose_apply, star_trivial, sq,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs => arg 2; ext w; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext r; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun w _ => ?_
  ring

theorem diag_qf {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ) (x : Fin N → ℝ) :
    x ⬝ᵥ ((U * diagonal d * Uᴴ) *ᵥ x) = ∑ i, d i * (∑ r, U r i * x r) ^ 2 := by
  simp only [dotProduct, mulVec, mul_apply, conjTranspose_apply, star_trivial, sq,
    Finset.mul_sum, Finset.sum_mul, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  conv_rhs => arg 2; ext w; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext r; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun w _ => ?_
  ring

theorem spec_qf {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (x : Fin N → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ i, hM.eigenvalues i *
      (∑ r, (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) r i * x r) ^ 2 := by
  have hs : M = (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      diagonal (fun i => hM.eigenvalues i) * (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᴴ := by
    conv_lhs => rw [hM.spectral_theorem]
    simp [Matrix.star_eq_conjTranspose]
  have h2 : x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (((hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      diagonal (fun i => hM.eigenvalues i) * (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᴴ) *ᵥ x) := by
    rw [← hs]
  rw [h2, diag_qf]

theorem vmv_qf {N : ℕ} (a x : Fin N → ℝ) :
    x ⬝ᵥ (vecMulVec a a *ᵥ x) = (∑ r, a r * x r) ^ 2 := by
  simp only [dotProduct, mulVec, vecMulVec, of_apply, sq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-- PSD of a Gram-minus-rank-one matrix, as an inequality of quadratic forms. -/
theorem psd_iff_qf {ι : Type*} [Fintype ι] {N : ℕ} (U : ι → Fin N → ℝ) (a : Fin N → ℝ) :
    (colMat U * (colMat U)ᵀ - vecMulVec a a).PosSemidef ↔
      ∀ x : Fin N → ℝ, (∑ r, a r * x r) ^ 2 ≤ ∑ j, (∑ r, U j r * x r) ^ 2 := by
  have hq : ∀ x : Fin N → ℝ, star x ⬝ᵥ ((colMat U * (colMat U)ᵀ - vecMulVec a a) *ᵥ x) =
      ∑ j, (∑ r, U j r * x r) ^ 2 - (∑ r, a r * x r) ^ 2 := by
    intro x
    rw [star_trivial, sub_mulVec, dotProduct_sub, ← conjTranspose_eq_transpose_of_trivial,
      gram_qf, vmv_qf]
    rfl
  constructor
  · intro h x
    have := h.dotProduct_mulVec_nonneg x
    rw [hq] at this
    linarith
  · intro h
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · unfold IsHermitian
      ext i j
      simp [conjTranspose_apply, vecMulVec_apply, mul_apply, colMat, mul_comm]
    · rw [hq]; linarith [h x]


theorem sum_le_sum_pos {N : ℕ} (f g : Fin N → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ i, f i * g i ≤ ∑ i : {i // 0 < f i}, f i * g i := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => 0 < f i) (fun x => by simp)
    (fun i => f i * g i), Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · exact le_rfl
  · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (hg i)

section Star

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
  (A : Matrix (Fin N) (EdgeSlot V) ℝ) (C : Finset V)

theorem hMv (v : V) :
    (starMat A C v * (starMat A C v)ᴴ - anchorMat A C * (anchorMat A C)ᴴ).IsHermitian :=
  (isHermitian_mul_conjTranspose_self (starMat A C v)).sub
    (isHermitian_mul_conjTranspose_self (anchorMat A C))

/-- positive eigen-indices of `M_v` -/
abbrev Pidx (v : V) : Type := {i : Fin N // 0 < (hMv A C v).eigenvalues i}

noncomputable def Tcol (v : V) (i : Pidx A C v) : Fin N → ℝ := fun r =>
  ((hMv A C v).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) r i.1 *
    Real.sqrt ((hMv A C v).eigenvalues i.1)

theorem card_Pidx (v : V) : Fintype.card (Pidx A C v) = kDim A C v := by
  unfold kDim RHLinalg.posIndex
  rw [Fintype.card_subtype]

theorem star_bound (v : V) (x : Fin N → ℝ) :
    ∑ w : C, (∑ r, colS A s(v, w.1) r * x r) ^ 2 ≤
      ∑ i : Pidx A C v, (∑ r, Tcol A C v i r * x r) ^ 2 +
        ∑ k : anchorEdges C, (∑ r, A r k.1 * x r) ^ 2 := by
  classical
  set hM := hMv A C v
  have h1 : x ⬝ᵥ ((starMat A C v * (starMat A C v)ᴴ - anchorMat A C * (anchorMat A C)ᴴ) *ᵥ x) =
      ∑ w : C, (∑ r, colS A s(v, w.1) r * x r) ^ 2 -
        ∑ k : anchorEdges C, (∑ r, A r k.1 * x r) ^ 2 := by
    rw [sub_mulVec, dotProduct_sub, gram_qf, gram_qf]
    rfl
  have h2 := spec_qf hM x
  set U : Matrix (Fin N) (Fin N) ℝ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have h3 : ∑ i, hM.eigenvalues i * (∑ r, U r i * x r) ^ 2 ≤
      ∑ i : Pidx A C v, (∑ r, Tcol A C v i r * x r) ^ 2 := by
    have hT : ∀ i : Pidx A C v, (∑ r, Tcol A C v i r * x r) ^ 2 =
        hM.eigenvalues i.1 * (∑ r, U r i.1 * x r) ^ 2 := by
      intro i
      have hs : (∑ r, Tcol A C v i r * x r) =
          Real.sqrt (hM.eigenvalues i.1) * ∑ r, U r i.1 * x r := by
        simp only [Tcol, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [U]; ring
      rw [hs, mul_pow, Real.sq_sqrt i.2.le]
    rw [Finset.sum_congr rfl (fun i _ => hT i)]
    exact sum_le_sum_pos _ _ (fun _ => sq_nonneg _)
  linarith [h1, h2, h3]

theorem pair_sum (u v : V) (huv : u ≠ v) (G : V × C → ℝ) :
    ∑ p : {p : V × C // p.1 ∈ s(u, v)}, G p.1 = ∑ w : C, G (u, w) + ∑ w : C, G (v, w) := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : V × C => p.1 ∈ s(u, v)) (fun x => by simp)
    (fun p => G p)]
  have : (Finset.univ.filter fun p : V × C => p.1 ∈ s(u, v)) = ({u, v} : Finset V) ×ˢ Finset.univ := by
    ext p; simp
  rw [this, Finset.sum_product, Finset.sum_pair huv]

theorem edge_rep (u v : V) (huv : u ≠ v) (hgood : AnchorGood A C s(u, v)) :
    ∃ β : Pidx A C u ⊕ (Pidx A C v ⊕ anchorEdges C) → ℝ,
      ∑ i, β (Sum.inl i) • Tcol A C u i + ∑ i, β (Sum.inr (Sum.inl i)) • Tcol A C v i +
        ∑ k, (Real.sqrt 3 * β (Sum.inr (Sum.inr k))) • Aᵀ k.1 = colS A s(u, v) ∧
      ∑ j, β j ^ 2 ≤ 1 := by
  classical
  set F : Pidx A C u ⊕ (Pidx A C v ⊕ anchorEdges C) → Fin N → ℝ :=
    Sum.elim (Tcol A C u) (Sum.elim (Tcol A C v) (fun k => Real.sqrt 3 • Aᵀ k.1)) with hFdef
  have hend := (psd_iff_qf _ _).1 ((lev_le_one_iff _ _).1 hgood)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hF : lev F (colS A s(u, v)) ≤ 1 := by
    refine (lev_le_one_iff _ _).2 ((psd_iff_qf _ _).2 fun x => ?_)
    have hx := hend x
    rw [Fintype.sum_sum_type] at hx
    simp only [endpointCols, Sum.elim_inl, Sum.elim_inr] at hx
    rw [pair_sum C u v huv (fun p => (∑ r, colS A s(p.1, p.2.1) r * x r) ^ 2)] at hx
    have hu := star_bound A C u x
    have hv := star_bound A C v x
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [hFdef, Sum.elim_inl, Sum.elim_inr]
    have hk : ∀ k : anchorEdges C, (∑ r, (Real.sqrt 3 • Aᵀ k.1) r * x r) ^ 2 =
        3 * (∑ r, A r k.1 * x r) ^ 2 := by
      intro k
      have : (∑ r, (Real.sqrt 3 • Aᵀ k.1) r * x r) = Real.sqrt 3 * ∑ r, A r k.1 * x r := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        simp [transpose_apply]; ring
      rw [this, mul_pow, h3]
    rw [Finset.sum_congr rfl (fun k _ => hk k), ← Finset.mul_sum]
    have hk' : ∀ k : anchorEdges C, (∑ r, Aᵀ k.1 r * x r) = ∑ r, A r k.1 * x r := fun k => rfl
    simp only [hk'] at hx
    linarith
  have hrep : ∃ c : Pidx A C u ⊕ (Pidx A C v ⊕ anchorEdges C) → ℝ,
      ∑ i, c i • F i = colS A s(u, v) := by
    by_contra hne
    push Not at hne
    have : lev F (colS A s(u, v)) = ⊤ := by
      unfold lev
      exact iInf_eq_top.2 fun c => iInf_eq_top.2 fun h => absurd h (hne c)
    rw [this] at hF
    exact absurd hF (by simp)
  obtain ⟨β, hβ, hlev⟩ := lev_attained F _ hrep
  refine ⟨β, ?_, ?_⟩
  · rw [← hβ, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [hFdef, Sum.elim_inl, Sum.elim_inr, smul_smul]
    rw [add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  · rw [hlev] at hF
    exact ENNReal.ofReal_le_one.mp hF

end Star

end WeightedSpectralSketch.LowerBound.DECAux

open WeightedSpectralSketch.LowerBound WeightedSpectralSketch.LowerBound.DECAux

theorem solution {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (A : Matrix (Fin N) (EdgeSlot V) ℝ) (C : Finset V) :
    ∃ (B : Matrix (Fin (KDim A C)) (EdgeSlot {v // v ∉ C}) ℝ)
      (T : Matrix (Fin N) (Fin (KDim A C)) ℝ)
      (c : EdgeSlot {v // v ∉ C} → anchorEdges C → ℝ),
      IsIncidence B ∧
      (∀ e, AnchorGood A C (liftEdge C e).1 →
        Aᵀ (liftEdge C e) = T *ᵥ Bᵀ e + anchorMat A C *ᵥ c e ∧ ∑ k, c e k ^ 2 ≤ 3) ∧
      (∀ e, ¬ AnchorGood A C (liftEdge C e).1 → Bᵀ e = 0 ∧ c e = 0) := by
  classical
  have hcard : Fintype.card (Σ w : {v // v ∉ C}, Pidx A C w.1) = KDim A C := by
    rw [Fintype.card_sigma]
    simp only [card_Pidx]
    unfold KDim
    exact (Finset.sum_subtype _ (fun x => by simp) _).symm
  set Φ : Fin (KDim A C) ≃ Σ w : {v // v ∉ C}, Pidx A C w.1 :=
    (Fintype.equivFinOfCardEq hcard).symm with hΦ
  set T : Matrix (Fin N) (Fin (KDim A C)) ℝ := fun r k => Tcol A C (Φ k).1.1 (Φ k).2 r with hT
  have hTcol : ∀ (w : {v // v ∉ C}) (i : Pidx A C w.1),
      T *ᵥ Pi.single (Φ.symm ⟨w, i⟩) 1 = Tcol A C w.1 i := by
    intro w i
    rw [mulVec_single_one]
    ext r
    show Tcol A C (Φ (Φ.symm ⟨w, i⟩)).1.1 (Φ (Φ.symm ⟨w, i⟩)).2 r = _
    rw [Equiv.apply_symm_apply]
  have hedge : ∀ e : EdgeSlot {v // v ∉ C}, AnchorGood A C (liftEdge C e).1 →
      ∃ (b : Fin (KDim A C) → ℝ) (c : anchorEdges C → ℝ), (∀ r, b r ≠ 0 → (Φ r).1 ∈ e.1) ∧
        Aᵀ (liftEdge C e) = T *ᵥ b + anchorMat A C *ᵥ c ∧ ∑ k, c k ^ 2 ≤ 3 := by
    rintro ⟨e, he⟩ hg
    have hcol : colS A (liftEdge C ⟨e, he⟩).1 = Aᵀ (liftEdge C ⟨e, he⟩) := by
      unfold colS
      rw [dif_neg (liftEdge C ⟨e, he⟩).2]
    revert hg hcol
    induction e using Sym2.ind with
    | h u v =>
      intro hg hcol
      have huv : u ≠ v := by simpa using he
      have hl : (liftEdge C ⟨s(u, v), he⟩).1 = s(u.1, v.1) := by simp [liftEdge]
      rw [hl] at hg hcol
      have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      obtain ⟨β, hβ, hβ1⟩ := edge_rep A C u.1 v.1 huv' hg
      refine ⟨∑ i, β (Sum.inl i) • Pi.single (Φ.symm ⟨u, i⟩) 1 +
          ∑ i, β (Sum.inr (Sum.inl i)) • Pi.single (Φ.symm ⟨v, i⟩) 1,
        fun k => Real.sqrt 3 * β (Sum.inr (Sum.inr k)), ?_, ?_, ?_⟩
      · intro r hr
        by_contra hmem
        apply hr
        have h1 : ∀ i : Pidx A C u.1, r ≠ Φ.symm ⟨u, i⟩ := by
          intro i h; apply hmem; rw [h]; simp
        have h2 : ∀ i : Pidx A C v.1, r ≠ Φ.symm ⟨v, i⟩ := by
          intro i h; apply hmem; rw [h]; simp
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_zero (fun i _ => by rw [Pi.single_apply, if_neg (h1 i), mul_zero]),
          Finset.sum_eq_zero (fun i _ => by rw [Pi.single_apply, if_neg (h2 i), mul_zero]), add_zero]
      · rw [← hcol, ← hβ, mulVec_add, mulVec_sum, mulVec_sum]
        simp only [mulVec_smul, hTcol]
        congr 1
        ext r
        simp [mulVec, dotProduct, anchorMat, Finset.sum_apply, transpose_apply, mul_comm]
      · have hs := hβ1
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hs
        have hn1 : 0 ≤ ∑ i : Pidx A C u.1, β (Sum.inl i) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hn2 : 0 ≤ ∑ i : Pidx A C v.1, β (Sum.inr (Sum.inl i)) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        simp only [mul_pow, h3, ← Finset.mul_sum]
        linarith
  choose bf cf hbf using hedge
  refine ⟨Matrix.of fun r e => if h : AnchorGood A C (liftEdge C e).1 then bf e h r else 0, T,
    fun e => if h : AnchorGood A C (liftEdge C e).1 then cf e h else 0, ?_, ?_, ?_⟩
  · refine ⟨fun r => (Φ r).1, fun r e hne => ?_⟩
    simp only [of_apply] at hne
    split_ifs at hne with h
    · exact (hbf e h).1 r hne
    · exact absurd rfl hne
  · intro e h
    have hB : (Matrix.of fun r e => if h : AnchorGood A C (liftEdge C e).1 then bf e h r else 0)ᵀ e
        = bf e h := by
      ext r; simp [h]
    rw [hB]
    beta_reduce
    simp only [dif_pos h]
    exact (hbf e h).2
  · intro e h
    constructor
    · ext r; simp [h]
    · simp [h]
