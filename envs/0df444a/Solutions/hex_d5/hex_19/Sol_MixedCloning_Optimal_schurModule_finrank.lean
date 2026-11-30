-- Prove2me | solution 1 for MixedCloning.Optimal.schurModule_finrank
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:55.409975+00:00
-- url     : https://prove2.me/submissions/08a5595b-214b-4bb7-b3e1-c615d103c840

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur
import Theorems.hex_d3.hex_f1.Thm_KWSpectrum_Estimator_eq_20

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

namespace SWA2

open WithLp

theorem finrank_range_eq_rank {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin M)) = M.rank := by
  rw [Matrix.rank_eq_finrank_range_toLin M (PiLp.basisFun 2 ℂ ι) (PiLp.basisFun 2 ℂ ι)]
  rfl

/-- word reindexing along the cell numbering -/
def wordEquiv {d n : ℕ} (Y : QAlgorithms.Schur.Partition d n) :
    (Fin n → Fin d) ≃ (Cell Y.val → Fin d) :=
  Equiv.arrowCongr (QAlgorithms.Schur.cellNumbering Y).symm (Equiv.refl _)

theorem young_reindex {d n : ℕ} (Y : QAlgorithms.Schur.Partition d n) :
    youngOperator Y.val d =
      Matrix.reindex (wordEquiv Y) (wordEquiv Y) (QAlgorithms.Schur.tensorYoungOperator Y) := by
  ext i j
  simp only [youngOperator, QAlgorithms.Schur.tensorYoungOperator, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, wordEquiv,
    QAlgorithms.Schur.rowPermutations, QAlgorithms.Schur.columnPermutations,
    Equiv.arrowCongr_symm, Equiv.refl_symm]
  generalize QAlgorithms.Schur.cellNumbering Y = c
  refine Finset.sum_equiv (Equiv.permCongr c) ?_ ?_
  · intro a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h k
      simpa [Equiv.permCongr_apply] using h (c.symm k)
    · intro h x
      simpa [Equiv.permCongr_apply] using h (c x)
  · intro a _
    refine Finset.sum_equiv (Equiv.permCongr c) ?_ ?_
    · intro b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h k
        simpa [Equiv.permCongr_apply] using h (c.symm k)
      · intro h x
        simpa [Equiv.permCongr_apply] using h (c x)
    · intro b _
      rw [Equiv.Perm.sign_permCongr]
      congr 1
      simp only [cellPermutation, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply]
      have hmul : Equiv.permCongr c (a * b) = Equiv.permCongr c a * Equiv.permCongr c b := by
        ext k; simp [Equiv.permCongr_apply]
      rw [← hmul]
      have hpt : ∀ k, (Equiv.permCongr c (a * b)).symm k = c ((a * b).symm (c.symm k)) :=
        fun k => rfl
      congr 1
      apply propext
      constructor
      · intro h; funext k
        simp only [Function.comp_apply, Equiv.arrowCongr_apply, hpt, Equiv.symm_symm,
          Equiv.symm_apply_apply, Equiv.coe_refl, id]
        rw [h]; rfl
      · intro h; funext x
        have := congrFun h (c x)
        simp only [Function.comp_apply, Equiv.arrowCongr_apply, hpt, Equiv.symm_symm,
          Equiv.symm_apply_apply, Equiv.coe_refl, id] at this
        exact this

theorem piKron_one' {d n : ℕ} : QAlgorithms.piKron n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext x y
  simp only [QAlgorithms.piKron, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem qalg_finrank {d n : ℕ} (Y : QAlgorithms.Schur.Partition d n) :
    (Module.finrank ℂ (QAlgorithms.Schur.schurModule Y) : ℂ) =
      ((Finset.univ.filter (QAlgorithms.Schur.IsSemistandardFilling Y)).card : ℂ) := by
  have h := KWSpectrum.Estimator.eq_20 Y 1 (one_mem _) (fun _ => 1)
  have hid : QAlgorithms.Schur.polynomialRepresentation Y
      (1 * Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) * star 1) = LinearMap.id := by
    ext v
    simp only [Complex.ofReal_one, Matrix.diagonal_one, star_one, mul_one,
      QAlgorithms.Schur.polynomialRepresentation, piKron_one', Matrix.toLpLin_one,
      LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearMap.id_comp,
      ContinuousLinearMap.coe_coe, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      LinearMap.id_apply]
  rw [hid, LinearMap.trace_id] at h
  rw [h]
  simp [QAlgorithms.Schur.schurPolynomial]

theorem ssf_iff {d n : ℕ} (Y : QAlgorithms.Schur.Partition d n) (T : Cell Y.val → Fin d) :
    QAlgorithms.Schur.IsSemistandardFilling Y T ↔ IsSSYT Y.val d T := by
  constructor
  · intro h
    refine ⟨fun a b hr hc => ?_, fun a b hc hr => (h a b).2 hc hr⟩
    rcases hc.lt_or_eq with hc | hc
    · exact (h a b).1 hr hc
    · rw [Subtype.ext (Prod.ext hr hc)]
  · intro h a b
    exact ⟨fun hr hc => h.1 a b hr hc.le, fun hc hr => h.2 a b hc hr⟩

theorem finrank_le_height {L : YoungDiagram} {d : ℕ} (hL : height L ≤ d) :
    Module.finrank ℂ (schurModule L d) = schurCount L d := by
  let Y : QAlgorithms.Schur.Partition d L.card := ⟨L, rfl, hL⟩
  have h1 : Module.finrank ℂ (schurModule L d) =
      Module.finrank ℂ (QAlgorithms.Schur.schurModule Y) := by
    rw [schurModule, QAlgorithms.Schur.schurModule, finrank_range_eq_rank,
      finrank_range_eq_rank]
    change (youngOperator Y.val d).rank = _
    rw [young_reindex Y, Matrix.rank_reindex]
  have h2 := qalg_finrank Y
  rw [← h1] at h2
  rw [Nat.cast_inj] at h2
  rw [h2, schurCount, Fintype.card_subtype]
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ssf_iff Y T

/-- column antisymmetrizer kills everything when the first column is too long -/
theorem young_zero {L : YoungDiagram} {d : ℕ} (hL : d < height L) : youngOperator L d = 0 := by
  ext i j
  simp only [youngOperator, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  -- j has a repeated letter in column 0
  have hmem : ∀ k : Fin (height L), ((k : ℕ), 0) ∈ L.cells := fun k =>
    YoungDiagram.mem_iff_lt_colLen.mpr k.2
  obtain ⟨k1, k2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (height L) => j ⟨((k : ℕ), 0), hmem k⟩) (by simpa using hL)
  set x1 : Cell L := ⟨((k1 : ℕ), 0), hmem k1⟩
  set x2 : Cell L := ⟨((k2 : ℕ), 0), hmem k2⟩
  have hx : x1 ≠ x2 := by
    intro h; apply hne; apply Fin.ext
    have := congrArg (fun x : Cell L => x.val.1) h
    simpa [x1, x2] using this
  set τ := Equiv.swap x1 x2
  have hτ : ∀ c, (τ c).val.2 = c.val.2 := by
    intro c
    rcases eq_or_ne c x1 with rfl | h1
    · simp [τ, x1, x2]
    rcases eq_or_ne c x2 with rfl | h2
    · simp [τ, x1, x2]
    simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hjτ : j ∘ τ = j := by
    funext c
    simp only [Function.comp_apply]
    rcases eq_or_ne c x1 with rfl | h1
    · simp only [τ, Equiv.swap_apply_left]; exact heq.symm
    rcases eq_or_ne c x2 with rfl | h2
    · simp only [τ, Equiv.swap_apply_right]; exact heq
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  set S := Finset.univ.filter (fun p : Equiv.Perm (Cell L) => ∀ c, (p c).val.2 = c.val.2)
  set f : Equiv.Perm (Cell L) → ℂ := fun b =>
    (((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ) * cellPermutation L d (a * b) i j
  change ∑ b ∈ S, f b = 0
  have hS : ∑ b ∈ S, f (b * τ) = ∑ b ∈ S, f b := by
    refine Finset.sum_equiv (Equiv.mulRight τ) ?_ (fun b _ => rfl)
    intro b
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight,
      Equiv.Perm.mul_apply]
    constructor
    · intro h c; rw [h, hτ]
    · intro h c
      have := h (τ c)
      simp only [τ, Equiv.swap_apply_self] at this
      rw [this, ← hτ c]
  have hneg : ∀ b, f (b * τ) = - f b := by
    intro b
    simp only [f, Equiv.Perm.sign_mul, τ, Equiv.Perm.sign_swap hx]
    have : cellPermutation L d (a * (b * Equiv.swap x1 x2)) i j = cellPermutation L d (a * b) i j := by
      simp only [cellPermutation]
      congr 1
      apply propext
      have e : j ∘ ⇑(a * (b * Equiv.swap x1 x2)).symm = j ∘ ⇑(a * b).symm := by
        funext c
        have := congrFun hjτ (((a * b).symm) c)
        simp only [Function.comp_apply] at this ⊢
        rw [← this]
        simp [τ, Equiv.Perm.mul_def]
      rw [e]
    rw [this]
    push_cast
    ring
  simp only [hneg, Finset.sum_neg_distrib] at hS
  linear_combination (-1/2 : ℂ) * hS

theorem finrank_main (L : YoungDiagram) (d : ℕ) :
    Module.finrank ℂ (schurModule L d) = schurCount L d := by
  by_cases hL : height L ≤ d
  · exact finrank_le_height hL
  · push Not at hL
    rw [schurModule, young_zero hL, map_zero, LinearMap.range_zero, finrank_bot]
    rw [schurCount, eq_comm, Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨T, hT⟩
    have hmem : ∀ k : Fin (height L), ((k : ℕ), 0) ∈ L.cells := fun k =>
      YoungDiagram.mem_iff_lt_colLen.mpr k.2
    have hinj : Function.Injective (fun k : Fin (height L) => T ⟨((k : ℕ), 0), hmem k⟩) := by
      intro k1 k2 h
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact absurd h (ne_of_lt (hT.2 _ _ rfl h'))
      · exact absurd h.symm (ne_of_lt (hT.2 _ _ rfl h'))
    have := Fintype.card_le_of_injective _ hinj
    simp at this
    omega

end SWA2

end MixedCloning.Optimal

open MixedCloning.Optimal in
theorem solution (L : YoungDiagram) (d : ℕ) :
    Module.finrank ℂ (schurModule L d) = schurCount L d :=
  MixedCloning.Optimal.SWA2.finrank_main L d
