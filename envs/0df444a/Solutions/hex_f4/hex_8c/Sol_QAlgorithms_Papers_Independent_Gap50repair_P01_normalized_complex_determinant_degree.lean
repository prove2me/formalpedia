-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap50repair.P01.normalized_complex_determinant_degree
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:55:32.778875+00:00
-- url     : https://prove2.me/submissions/3330b5e1-5906-472c-93ff-78f5c010031a

import Theorems.hex_d2.hex_94.Thm_QAlgorithms_Papers_Independent_Gap50repair_P01_complex_linearity_blocks
import Theorems.hex_75.hex_ab.Thm_QAlgorithms_Papers_Independent_Gap50repair_P01_classical_extension_degree_independence
import Theorems.hex_34.hex_db.Thm_QAlgorithms_Papers_Independent_Gap50repair_P01_symplectic_polar_topology


/-!
# The normalized complex determinant and the Conley–Zehnder winding number

The Hermitian pencil calculation below reuses the argument from the verified
proof of `classical_extension_degree_independence`. The local Cayley charts
allow any unit scalar outside the spectrum as the cut. The final comparison
uses the symplectic polar deformation and lifts of based loops in the circle.
-/

noncomputable section

open Set Filter QuadraticMap QuadraticForm
open scoped Topology

namespace NormalizedCZ

attribute [local instance] Classical.propDecidable

section Inertia

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]

lemma sigPos_le_finrank (Q : QuadraticForm ℝ M) : sigPos Q ≤ Module.finrank ℝ M := by
  obtain ⟨V, hV, -⟩ := exists_finrank_eq_sigPos_and_posDef Q
  rw [← hV]
  exact V.finrank_le

lemma sigPos_prod (Q : QuadraticForm ℝ M) (S : QuadraticForm ℝ N) :
    sigPos (Q.prod S) = sigPos Q + sigPos S := by
  classical
  obtain ⟨w, hw⟩ := Q.equivalent_weightedSumSquares
  obtain ⟨v, hv⟩ := S.equivalent_weightedSumSquares
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hw,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares hv]
  let W := weightedSumSquares ℝ (Sum.elim w v)
  have he : Equivalent (Q.prod S) W := (hw.prod hv).trans ⟨{
    toLinearEquiv := (LinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ)).symm
    map_app' := by
      rintro ⟨x, y⟩
      simp [W, weightedSumSquares_apply, prod_apply, Fintype.sum_sum_type] }⟩
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares he]
  change {i | 0 < Sum.elim w v i}.ncard = _
  rw [Set.ncard_eq_toFinset_card' _, Set.ncard_eq_toFinset_card' _, Set.ncard_eq_toFinset_card' _]
  have hs : ({i | 0 < Sum.elim w v i} : Set _).toFinset =
      ({i | 0 < w i} : Set _).toFinset.disjSum ({i | 0 < v i} : Set _).toFinset := by
    ext (i | j) <;> simp
  rw [hs, Finset.card_disjSum]

lemma sigPos_eq_signature_compl {Q : QuadraticForm ℝ M} (h : Q.radical = ⊥) :
    sigPos Q + sigNeg Q = Module.finrank ℝ M := by
  have hr := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [h, finrank_bot, Nat.add_zero] at hr
  exact hr

lemma sigPos_congr_restrict {P : Submodule ℝ M} {Q : QuadraticForm ℝ M} :
    sigPos (Q.restrict P) =
      (Finset.range (Module.finrank ℝ M + 1) |>.filter
        (fun d => ∃ U : Submodule ℝ M, U ≤ P ∧ Module.finrank ℝ U = d ∧
          ∀ u ∈ U, u ≠ 0 → 0 < Q u)).sup id := by
  classical
  apply le_antisymm
  · obtain ⟨U, hU, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.restrict P)
    let U' : Submodule ℝ M := U.map P.subtype
    have hdim : Module.finrank ℝ U' = Module.finrank ℝ U :=
      (Submodule.equivMapOfInjective P.subtype P.subtype_injective U).finrank_eq.symm
    have hbound : sigPos (Q.restrict P) < Module.finrank ℝ M + 1 :=
      Nat.lt_succ_of_le ((hdim.trans hU) ▸ U'.finrank_le)
    apply Finset.le_sup (f := id)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hbound,
      U', ?_, hdim.trans hU, ?_⟩
    · rintro u ⟨v, -, rfl⟩
      exact v.property
    · rintro u ⟨v, hv, rfl⟩ hne
      exact hpos ⟨v, hv⟩ (by simpa using hne)
  · apply Finset.sup_le
    intro d hd
    obtain ⟨U, hUP, hdim, hpos⟩ := (Finset.mem_filter.mp hd).2
    let U' : Submodule ℝ P := U.comap P.subtype
    change d ≤ sigPos (Q.restrict P)
    rw [← hdim, ← (Submodule.comapSubtypeEquivOfLe hUP).finrank_eq]
    apply (sigPos_isGreatest (Q.restrict P)).2
    refine ⟨U', rfl, ?_⟩
    intro u hu
    exact hpos u.val u.property (by simpa using hu)

end Inertia

section Continuity

variable {X M : Type*} [TopologicalSpace X] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [FiniteDimensional ℝ M]

/-- Strict positivity of a continuous family of quadratic forms on a fixed subspace
persists locally, by compactness of the unit sphere in the subspace. -/
lemma eventually_le_sigPos {Q : X → QuadraticForm ℝ M} {x : X}
    (hcont : Continuous fun z : X × M => Q z.1 z.2) :
    ∀ᶠ y in 𝓝 x, sigPos (Q x) ≤ sigPos (Q y) := by
  obtain ⟨V, hdim, hV⟩ := exists_finrank_eq_sigPos_and_posDef (Q x)
  have hpos : ∀ᶠ y in 𝓝 x, ∀ v ∈ Metric.sphere (0 : V) 1, 0 < Q y (v : M) := by
    apply (isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hc : Continuous (fun z : X × V => Q z.1 (z.2 : M)) :=
      hcont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hv' : v ≠ 0 := by
      intro h
      simp [h] at hv
    exact hc.continuousAt.eventually (lt_mem_nhds (hV v hv'))
  filter_upwards [hpos] with y hy
  rw [← hdim]
  apply (sigPos_isGreatest (Q y)).2
  refine ⟨V, rfl, ?_⟩
  intro v hv
  let r : ℝ := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hunit : r • v ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have h := hy (r • v) hunit
  change 0 < Q y (r • (v : M)) at h
  rw [QuadraticMap.map_smul, smul_eq_mul] at h
  exact pos_of_mul_pos_right h (mul_nonneg hr.le hr.le)

lemma eventually_eq_sigPos {Q : X → QuadraticForm ℝ M} {x : X}
    (hcont : Continuous fun z : X × M => Q z.1 z.2) (hnd : (Q x).radical = ⊥) :
    ∀ᶠ y in 𝓝 x, sigPos (Q y) = sigPos (Q x) := by
  have hp := eventually_le_sigPos (x := x) hcont
  have hn := eventually_le_sigPos (x := x) (Q := fun y => -Q y) hcont.neg
  filter_upwards [hp, hn] with y hpy hny
  change sigNeg (Q x) ≤ sigNeg (Q y) at hny
  have hx := sigPos_eq_signature_compl hnd
  have hy := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q y)
  omega

end Continuity
end NormalizedCZ

namespace NormalizedCZ
open QuadraticMap QuadraticForm

lemma sigPos_smul_of_pos {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (Q : QuadraticForm ℝ M) {r : ℝ} (hr : 0 < r) : sigPos (r • Q) = sigPos Q := by
  apply le_antisymm
  · obtain ⟨V, hdim, hV⟩ := exists_finrank_eq_sigPos_and_posDef (r • Q)
    apply (sigPos_isGreatest Q).2
    refine ⟨V, hdim, ?_⟩
    intro v hv
    exact pos_of_mul_pos_right (hV v hv) hr.le
  · obtain ⟨V, hdim, hV⟩ := exists_finrank_eq_sigPos_and_posDef Q
    apply (sigPos_isGreatest (r • Q)).2
    refine ⟨V, hdim, ?_⟩
    intro v hv
    exact mul_pos hr (hV v hv)

end NormalizedCZ

noncomputable section

open Set Filter Matrix QuadraticMap
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexConjugate

namespace NormalizedCZ

variable {d : Type*} [Fintype d]

set_option linter.unusedSectionVars false

private def pairing (H : Matrix d d ℂ) (v w : d → ℂ) : ℂ := star w ⬝ᵥ H *ᵥ v

private lemma pairing_conjTranspose (H : Matrix d d ℂ) (v w : d → ℂ) :
    pairing Hᴴ v w = star (pairing H w v) := by
  unfold pairing
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, Matrix.star_dotProduct,
    dotProduct_comm (star v)]

private lemma pairing_apply_mulVec (H T : Matrix d d ℂ) (v w : d → ℂ) :
    pairing H (T *ᵥ v) w = pairing (H * T) v w := by
  simp only [pairing, Matrix.mulVec_mulVec]

private lemma pairing_mulVec_apply (H T : Matrix d d ℂ) (v w : d → ℂ) :
    pairing H v (T *ᵥ w) = pairing (Tᴴ * H) v w := by
  unfold pairing
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private lemma pairing_smul (B : Matrix d d ℂ) (z : ℂ) (v w : d → ℂ) :
    pairing (z • B) v w = z * pairing B v w := by
  simp only [pairing, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private def realBilin (H : Matrix d d ℂ) : LinearMap.BilinForm ℝ (d → ℂ) :=
  LinearMap.mk₂ ℝ (fun v w => (pairing H v w).re)
    (by simp [pairing, Matrix.mulVec_add, dotProduct_add])
    (by simp [pairing, Matrix.mulVec_smul, dotProduct_smul])
    (by simp [pairing, star_add, add_dotProduct])
    (by simp [pairing, star_smul, smul_dotProduct])

private def hermitianQuad (H : Matrix d d ℂ) : QuadraticForm ℝ (d → ℂ) :=
  (realBilin H).toQuadraticMap

private lemma realBilin_apply (H : Matrix d d ℂ) (v w : d → ℂ) :
    realBilin H v w = (pairing H v w).re := rfl

private lemma hermitianQuad_apply (H : Matrix d d ℂ) (v : d → ℂ) :
    hermitianQuad H v = (pairing H v v).re := rfl

private lemma hermitianQuad_neg (H : Matrix d d ℂ) : hermitianQuad (-H) = -hermitianQuad H := by
  ext v
  simp [hermitianQuad_apply, pairing, Matrix.neg_mulVec, dotProduct_neg]

private lemma hermitianQuad_smul (t : ℝ) (H : Matrix d d ℂ) :
    hermitianQuad ((t : ℂ) • H) = t • hermitianQuad H := by
  ext v
  simp only [hermitianQuad_apply, pairing_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, _root_.smul_apply, smul_eq_mul]

private lemma continuous_hermitianQuad :
    Continuous (fun z : Matrix d d ℂ × (d → ℂ) => hermitianQuad z.1 z.2) := by
  simp only [hermitianQuad_apply, pairing, Matrix.mulVec, dotProduct, Pi.star_apply]
  fun_prop

private lemma realBilin_symm {H : Matrix d d ℂ} (hH : H.IsHermitian) (v w : d → ℂ) :
    realBilin H v w = realBilin H w v := by
  simp only [realBilin_apply]
  rw [← hH.eq, pairing_conjTranspose, Complex.star_def, Complex.conj_re, hH.eq]

private lemma pairing_eq_zero_of_forall_realBilin_eq_zero {H : Matrix d d ℂ}
    (V : Submodule ℂ (d → ℂ)) {v : d → ℂ}
    (hv : ∀ w ∈ V, realBilin H v w = 0) : ∀ w ∈ V, pairing H v w = 0 := by
  intro w hw
  have hre : (pairing H v w).re = 0 := hv w hw
  have him : (pairing H v w).im = 0 := by
    have h := hv (Complex.I • w) (V.smul_mem _ hw)
    simpa [realBilin_apply, pairing, star_smul, smul_dotProduct, Complex.star_def,
      neg_mul, Complex.I_mul_re] using h
  exact Complex.ext hre him

private lemma radical_hermitianQuad_restrict_eq_bot {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (V : Submodule ℂ (d → ℂ))
    (hnd : ∀ v ∈ V, (∀ w ∈ V, pairing H v w = 0) → v = 0) :
    ((hermitianQuad H).restrict (V.restrictScalars ℝ)).radical = ⊥ := by
  let B := (realBilin H).restrict (V.restrictScalars ℝ)
  have heq : B.toQuadraticMap = (hermitianQuad H).restrict (V.restrictScalars ℝ) := by
    ext v; rfl
  rw [← heq, QuadraticMap.radical_eq_ker_associated,
    QuadraticMap.associated_left_inverse (S := ℝ) (B₁ := B) (fun x y => realBilin_symm hH x y)]
  rw [Submodule.eq_bot_iff]
  intro v hv
  change B v = 0 at hv
  apply Subtype.ext
  apply hnd v v.property
  apply pairing_eq_zero_of_forall_realBilin_eq_zero V
  intro w hw
  exact DFunLike.congr_fun hv ⟨w, hw⟩

variable [DecidableEq d]

private lemma pairing_nondegenerate {H : Matrix d d ℂ} (hH : IsUnit H.det) {v : d → ℂ}
    (h : ∀ w, pairing H v w = 0) : v = 0 := by
  have hzero : H *ᵥ v = 0 := by
    ext i
    have hi := h (Pi.single i 1)
    simpa [pairing, Pi.star_single, single_dotProduct] using hi
  have h' := congrArg (fun x => H⁻¹ *ᵥ x) hzero
  simpa [Matrix.mulVec_mulVec, H.nonsing_inv_mul hH] using h'

private lemma radical_hermitianQuad_eq_bot {H : Matrix d d ℂ} (hHerm : H.IsHermitian)
    (hH : IsUnit H.det) : (hermitianQuad H).radical = ⊥ := by
  rw [hermitianQuad, QuadraticMap.radical_eq_ker_associated,
    QuadraticMap.associated_left_inverse (S := ℝ) (realBilin_symm hHerm), Submodule.eq_bot_iff]
  intro v hv
  apply pairing_nondegenerate hH
  have hv' : ∀ w ∈ (⊤ : Submodule ℂ (d → ℂ)), realBilin H v w = 0 :=
    fun w _ => DFunLike.congr_fun (LinearMap.mem_ker.mp hv) w
  exact fun w => pairing_eq_zero_of_forall_realBilin_eq_zero ⊤ hv' w trivial

end NormalizedCZ

namespace NormalizedCZ

open Set Filter Matrix QuadraticMap QuadraticForm
set_option linter.unusedSectionVars false

open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexConjugate

section Pencil
variable {d : Type*} [Fintype d] [DecidableEq d]

private def pencil (H T : Matrix d d ℂ) (s : ℝ) : Matrix d d ℂ :=
  H * (T - (s : ℂ) • 1)

private lemma pencil_hermitian {H T : Matrix d d ℂ} (hH : H.IsHermitian) (hT : Tᴴ * H = H * T)
    (s : ℝ) : (pencil H T s).IsHermitian := by
  change (H * (T - (s : ℂ) • 1))ᴴ = _
  unfold pencil
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    hH.eq, Matrix.conjTranspose_one, show star (s : ℂ) = s from Complex.conj_ofReal s,
    sub_mul, mul_sub, hT, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

private lemma continuous_pencil (H : Matrix d d ℂ) :
    Continuous (fun z : Matrix d d ℂ × ℝ => pencil H z.1 z.2) := by
  unfold pencil
  fun_prop

private def realSpectrum (T : Matrix d d ℂ) : Set ℝ :=
  {s | (pencil (1 : Matrix d d ℂ) T s).det = 0}

private lemma finite_realSpectrum (T : Matrix d d ℂ) : (realSpectrum T).Finite := by
  refine (T.charpoly.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn).subset ?_
  intro s hs
  change (s : ℂ) ∈ T.charpoly.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots T.charpoly_monic.ne_zero, Polynomial.IsRoot.def,
    Matrix.eval_charpoly]
  have h : (-(T - (s : ℂ) • 1)).det = 0 := by
    rw [Matrix.det_neg, show (T - (s : ℂ) • 1).det = 0 by simpa [realSpectrum, pencil] using hs, mul_zero]
  have hm : (s : ℂ) • (1 : Matrix d d ℂ) = Matrix.diagonal (fun _ => (s : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simpa only [neg_sub, hm, Matrix.scalar_apply] using h

private def pencilIndex (H T : Matrix d d ℂ) (s : ℝ) : ℕ :=
  sigPos (hermitianQuad (pencil H T s))

set_option maxHeartbeats 800000 in
private lemma eventually_eq_pencilIndex {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) {s : ℝ} (hs : s ∉ realSpectrum T) :
    ∀ᶠ z : Matrix d d ℂ × ℝ in 𝓝 (T, s), pencilIndex H z.1 z.2 = pencilIndex H T s := by
  have hcont : Continuous (fun z : (Matrix d d ℂ × ℝ) × (d → ℂ) =>
      hermitianQuad (pencil H z.1.1 z.1.2) z.2) := by
    have hprod : Continuous (fun z : (Matrix d d ℂ × ℝ) × (d → ℂ) =>
        (pencil H z.1.1 z.1.2, z.2)) :=
      ((continuous_pencil H).comp continuous_fst).prodMk continuous_snd
    have hq : Continuous (fun z : Matrix d d ℂ × (d → ℂ) => hermitianQuad z.1 z.2) :=
      continuous_hermitianQuad
    have hcomp := Continuous.comp (g := fun z : Matrix d d ℂ × (d → ℂ) => hermitianQuad z.1 z.2) hq hprod
    exact hcomp
  have hdet : IsUnit (pencil H T s).det := by
    rw [pencil, Matrix.det_mul]
    exact hHd.mul (isUnit_iff_ne_zero.mpr (by simpa [realSpectrum, pencil] using hs))
  have hrad : (hermitianQuad (pencil H T s)).radical = ⊥ :=
    radical_hermitianQuad_eq_bot (pencil_hermitian hH hT s) hdet
  exact @eventually_eq_sigPos (Matrix d d ℂ × ℝ) (d → ℂ) _ _ _ _
    (fun z => hermitianQuad (pencil H z.1 z.2)) (T, s) hcont hrad

private def spectralSpace (T : Matrix d d ℂ) (s : ℂ) : Submodule ℂ (d → ℂ) :=
  Module.End.maxGenEigenspace (toLin' T) s

private def spectralRange (T : Matrix d d ℂ) (s : ℂ) : Submodule ℂ (d → ℂ) :=
  ((toLin' T - s • 1) ^ Module.finrank ℂ (d → ℂ) : Module.End ℂ (d → ℂ)).range

private lemma spectralSpace_compl (T : Matrix d d ℂ) (s : ℂ) :
    IsCompl (spectralSpace T s) (spectralRange T s) := by
  let L : Module.End ℂ (d → ℂ) := (toLin' T - s • 1)
  let k := Module.finrank ℂ (d → ℂ)
  have hk : spectralSpace T s = (L ^ k).ker := by
    simp [spectralSpace, L, k, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.End.genEigenspace_nat]
  have hr : spectralRange T s = (L ^ k).range := rfl
  have hdis : Disjoint (spectralSpace T s) (spectralRange T s) := by
    simpa only [spectralSpace, ← Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.End.genEigenrange_nat, spectralRange] using
      (Module.End.generalized_eigenvec_disjoint_range_ker (toLin' T) s).symm
  refine ⟨hdis, codisjoint_iff.mpr ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (spectralSpace T s) (spectralRange T s)
  rw [hdis.eq_bot, finrank_bot, add_zero, hk, hr] at h
  have hsum := LinearMap.finrank_range_add_finrank_ker (L ^ k)
  apply Submodule.eq_top_of_finrank_eq
  rw [hk, hr]
  omega

private lemma pairing_pow_shift {H T : Matrix d d ℂ} (hT : Tᴴ * H = H * T) (s : ℝ)
    (k : ℕ) (v w : d → ℂ) :
    pairing H v (((toLin' T - (s : ℂ) • 1) ^ k : Module.End ℂ (d → ℂ)) w) =
    pairing H (((toLin' T - (s : ℂ) • 1) ^ k : Module.End ℂ (d → ℂ)) v) w := by
  let L : Matrix d d ℂ := T - (s : ℂ) • 1
  have hL : Lᴴ * H = H * L := by
    dsimp [L]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      star_trivial, sub_mul, mul_sub, hT,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  induction k generalizing v w with
  | zero => simp
  | succ k ih =>
    have he : (toLin' T - (s : ℂ) • 1 : Module.End ℂ (d → ℂ)) = toLin' L := by
      let e : Matrix d d ℂ ≃ₐ[ℂ] Module.End ℂ (d → ℂ) := Matrix.toLinAlgEquiv'
      change e T - (s : ℂ) • 1 = e L
      have hsc : e ((s : ℂ) • (1 : Matrix d d ℂ)) = (s : ℂ) • 1 := by
        rw [map_smul, map_one]
      change e T - (s : ℂ) • 1 = e (T - (s : ℂ) • 1)
      rw [map_sub, hsc]
    conv_lhs => rw [pow_succ, Module.End.mul_apply, ih, he]
    conv_rhs => rw [pow_succ', Module.End.mul_apply, he]
    simp only [Matrix.toLin'_apply, pairing_mulVec_apply, pairing_apply_mulVec, hL]

private lemma pairing_orthogonal_fitting {H T : Matrix d d ℂ} (hT : Tᴴ * H = H * T)
    (s : ℝ) {v w : d → ℂ} (hv : v ∈ spectralSpace T (s : ℂ)) (hw : w ∈ spectralRange T (s : ℂ)) :
    pairing H v w = 0 := by
  obtain ⟨w, rfl⟩ := hw
  have hv' : ((toLin' T - (s : ℂ) • 1) ^ Module.finrank ℂ (d → ℂ) :
      Module.End ℂ (d → ℂ)) v = 0 := by
    simpa only [spectralSpace, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.End.genEigenspace_nat, LinearMap.mem_ker] using hv
  rw [pairing_pow_shift hT, hv']
  simp [pairing]

private lemma pairing_left_add (H : Matrix d d ℂ) (v w x : d → ℂ) :
    pairing H (v + w) x = pairing H v x + pairing H w x := by
  simp [pairing, Matrix.mulVec_add, dotProduct_add]

private lemma pairing_right_add (H : Matrix d d ℂ) (v w x : d → ℂ) :
    pairing H v (w + x) = pairing H v w + pairing H v x := by
  simp [pairing, star_add, add_dotProduct]

private lemma spectralSpace_mapsTo (T : Matrix d d ℂ) (z : ℂ) :
    MapsTo (T.mulVec) (spectralSpace T z) (spectralSpace T z) := by
  intro v hv
  have hcomm : Commute (toLin' T : Module.End ℂ (d → ℂ)) (toLin' T - z • 1) :=
    (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)
  have hk : spectralSpace T z = ((toLin' T - z • 1) ^ Module.finrank ℂ (d → ℂ) :
      Module.End ℂ (d → ℂ)).ker := by
    rw [spectralSpace, Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat]
  change v ∈ spectralSpace T z at hv
  change (toLin' T) v ∈ spectralSpace T z
  rw [hk, LinearMap.mem_ker] at hv ⊢
  rw [← Module.End.mul_apply, ← (hcomm.pow_right _).eq, Module.End.mul_apply, hv, map_zero]

private lemma pairing_orthogonal_fitting_pencil {H T : Matrix d d ℂ}
    (hT : Tᴴ * H = H * T) (s r : ℝ) {v w : d → ℂ}
    (hv : v ∈ spectralSpace T (s : ℂ)) (hw : w ∈ spectralRange T (s : ℂ)) :
    pairing (pencil H T r) v w = 0 := by
  rw [pencil, ← pairing_apply_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  exact pairing_orthogonal_fitting hT s ((spectralSpace T (s : ℂ)).sub_mem
    (spectralSpace_mapsTo T s hv) ((spectralSpace T (s : ℂ)).smul_mem _ hv)) hw

private lemma sigPos_pencil_split {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hT : Tᴴ * H = H * T) (s r : ℝ) :
    pencilIndex H T r =
      sigPos ((hermitianQuad (pencil H T r)).restrict ((spectralSpace T (s : ℂ)).restrictScalars ℝ)) +
      sigPos ((hermitianQuad (pencil H T r)).restrict ((spectralRange T (s : ℂ)).restrictScalars ℝ)) := by
  let V := (spectralSpace T (s : ℂ)).restrictScalars ℝ
  let W := (spectralRange T (s : ℂ)).restrictScalars ℝ
  let Q := hermitianQuad (pencil H T r)
  have hcompl : IsCompl V W := (Submodule.isCompl_restrictScalars_iff (S := ℝ)).mpr (spectralSpace_compl T s)
  let e := V.prodEquivOfIsCompl W hcompl
  have heq : Equivalent ((Q.restrict V).prod (Q.restrict W)) Q := ⟨{
    toLinearEquiv := e
    map_app' := by
      rintro ⟨v, w⟩
      have hvw : pairing (pencil H T r) v w = 0 :=
        pairing_orthogonal_fitting_pencil hT s r v.property w.property
      have hwv : pairing (pencil H T r) w v = 0 := by
        have h := pairing_conjTranspose (pencil H T r) w v
        rw [(pencil_hermitian hH hT r).eq, hvw, star_zero] at h
        exact h
      change Q ((v : d → ℂ) + w) = Q v + Q w
      simp only [Q, hermitianQuad_apply, pairing_left_add, pairing_right_add, hvw, hwv,
        zero_add, add_zero, Complex.add_re] }⟩
  change sigPos Q = sigPos (Q.restrict V) + sigPos (Q.restrict W)
  rw [← heq.sigPos_eq, sigPos_prod]

private lemma radical_pencil_restrict_range {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) (s : ℝ) :
    ((hermitianQuad (pencil H T s)).restrict ((spectralRange T (s : ℂ)).restrictScalars ℝ)).radical = ⊥ := by
  apply radical_hermitianQuad_restrict_eq_bot (pencil_hermitian hH hT s)
  intro v hv hvv
  have hW : ∀ w, pairing (pencil H T s) v w = 0 := by
    intro w
    obtain ⟨⟨x, y⟩, hxy⟩ := (Submodule.prodEquivOfIsCompl _ _ (spectralSpace_compl T s)).surjective w
    rw [← hxy, Submodule.coe_prodEquivOfIsCompl', pairing_right_add, hvv _ y.property, add_zero]
    have hx := pairing_orthogonal_fitting_pencil hT s s x.property hv
    have h := pairing_conjTranspose (pencil H T s) v x
    rw [(pencil_hermitian hH hT s).eq, hx, star_zero] at h
    exact h
  have hshift : (T - (s : ℂ) • 1) *ᵥ v = 0 := by
    apply pairing_nondegenerate hHd
    intro w
    rw [pairing_apply_mulVec]
    exact hW w
  have hlin : (toLin' T - (s : ℂ) • 1 : Module.End ℂ (d → ℂ)) v = 0 := by
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.toLin'_apply] using hshift
  have hvs : v ∈ spectralSpace T (s : ℂ) := by
    change v ∈ Module.End.maxGenEigenspace _ _
    apply Module.End.eigenspace_le_maxGenEigenspace
    simpa [Module.End.eigenspace, Module.End.genEigenspace_nat, LinearMap.mem_ker] using (sub_eq_zero.mp (show T *ᵥ v - (s : ℂ) • v = 0 from hlin))
  exact Submodule.disjoint_def.mp (spectralSpace_compl T s).disjoint _ hvs hv

private lemma radical_scaled_pencil_space {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) (s r u : ℝ) (hrs : r ≠ s) :
    ((hermitianQuad (H * ((u : ℂ) • (T - (s : ℂ) • 1) + ((s - r : ℝ) : ℂ) • 1))).restrict
      ((spectralSpace T (s : ℂ)).restrictScalars ℝ)).radical = ⊥ := by
  let V := spectralSpace T (s : ℂ)
  let D : Module.End ℂ (d → ℂ) := toLin' T - (s : ℂ) • 1
  let B := H * ((u : ℂ) • (T - (s : ℂ) • 1) + ((s - r : ℝ) : ℂ) • 1)
  have hB : B.IsHermitian := by
    have heq : B = (u : ℂ) • pencil H T s + ((s - r : ℝ) : ℂ) • H := by
      simp [B, pencil, mul_add]
    rw [heq]
    exact ((pencil_hermitian hH hT s).smul (show IsSelfAdjoint (u : ℂ) from Complex.conj_ofReal u)).add
      (hH.smul (show IsSelfAdjoint ((s - r : ℝ) : ℂ) from Complex.conj_ofReal (s - r)))
  apply radical_hermitianQuad_restrict_eq_bot hB
  intro v hv hvv
  have hDmap : ∀ x ∈ V, D x ∈ V := by
    intro x hx
    exact V.sub_mem (spectralSpace_mapsTo T s hx) (V.smul_mem _ hx)
  let R : Module.End ℂ V := D.restrict hDmap
  have hnil : IsNilpotent R := by
    refine ⟨Module.finrank ℂ (d → ℂ), ?_⟩
    rw [Module.End.pow_restrict]
    ext x i
    have hx : (D ^ Module.finrank ℂ (d → ℂ)) x.val = 0 := by
      simpa only [V, spectralSpace, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
        Module.End.genEigenspace_nat, LinearMap.mem_ker, D] using x.property
    exact congrFun hx i
  let c : ℂ := (s - r : ℝ)
  have hc : c ≠ 0 := by
    change ((s - r : ℝ) : ℂ) ≠ 0
    exact_mod_cast sub_ne_zero.mpr hrs.symm
  have hunit : IsUnit ((u : ℂ) • R + c • 1) := by
    have hh : IsNilpotent (((u : ℂ) / c) • R : Module.End ℂ V) := hnil.smul _
    have hu := IsNilpotent.isUnit_one_sub (R := Module.End ℂ V)
      (IsNilpotent.neg (R := Module.End ℂ V) hh)
    have ha : IsUnit (c • (1 : Module.End ℂ V)) := by
      refine ⟨⟨c • 1, c⁻¹ • 1, ?_, ?_⟩, rfl⟩ <;>
        simp [smul_smul, hc]
    have h := ha.mul hu
    have eq : (c • (1 : Module.End ℂ V)) * (1 - -(((u : ℂ) / c) • R)) =
        (u : ℂ) • R + c • 1 := by
      have hc' : c * ((u : ℂ) / c) = u := by field_simp
      ext x i
      change c * (x.val i - -( (u : ℂ) / c * (R x).val i)) = (u : ℂ) * (R x).val i + c * x.val i
      linear_combination (R x).val i * hc' 
    rwa [eq] at h
  have hVsep : ∀ x ∈ V, (∀ w ∈ V, pairing H x w = 0) → x = 0 := by
    intro x hx hpair
    apply pairing_nondegenerate hHd
    intro w
    obtain ⟨⟨y, z⟩, hyz⟩ := (Submodule.prodEquivOfIsCompl _ _ (spectralSpace_compl T s)).surjective w
    rw [← hyz, Submodule.coe_prodEquivOfIsCompl', pairing_right_add, hpair _ y.property,
      pairing_orthogonal_fitting hT s hx z.property, add_zero]
  let v' : V := ⟨v, hv⟩
  have heval (w : d → ℂ) :
      pairing H (((u : ℂ) • R + c • 1) v').val w = pairing B v w := by
    change _ = pairing (H * _) v w
    rw [← pairing_apply_mulVec]
    congr 1
    simp [v', R, D, c, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.toLin'_apply]
  have hzero : ((u : ℂ) • R + c • 1) v' = 0 := by
    apply Subtype.ext
    exact hVsep _ (Submodule.coe_mem _) (fun w hw => (heval w).trans (hvv w hw))
  have hinj : Function.Injective (fun x : V => ((u : ℂ) • R + c • 1) x) := by
    obtain ⟨q, hq⟩ := hunit
    change ↑q = (u : ℂ) • R + c • 1 at hq
    rw [← hq]
    refine Function.LeftInverse.injective (g := fun x => (↑q⁻¹ : Module.End ℂ V) x) ?_
    intro x
    change ((↑q⁻¹ : Module.End ℂ V) * ↑q) x = x
    simp
  exact congrArg Subtype.val (hinj (hzero.trans (map_zero _).symm))

set_option maxHeartbeats 800000 in
private lemma sigPos_scaled_pencil_space {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) (s r : ℝ) (hrs : r ≠ s) :
    sigPos ((hermitianQuad (pencil H T r)).restrict ((spectralSpace T (s : ℂ)).restrictScalars ℝ)) =
      sigPos ((hermitianQuad (((s - r : ℝ) : ℂ) • H)).restrict
        ((spectralSpace T (s : ℂ)).restrictScalars ℝ)) := by
  let V := (spectralSpace T (s : ℂ)).restrictScalars ℝ
  let B (u : ℝ) := H * ((u : ℂ) • (T - (s : ℂ) • 1) + ((s - r : ℝ) : ℂ) • 1)
  let Q (u : ℝ) := (hermitianQuad (B u)).restrict V
  have hb : Continuous B := by unfold B; fun_prop
  have hcont : Continuous (fun z : ℝ × V => Q z.1 z.2) := by
    change Continuous (fun z : ℝ × V => hermitianQuad (B z.1) (z.2 : d → ℂ))
    have h : Continuous (fun z : ℝ × V => (B z.1, (z.2 : d → ℂ))) :=
      (hb.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have hq : Continuous (fun z : Matrix d d ℂ × (d → ℂ) => hermitianQuad z.1 z.2) :=
      continuous_hermitianQuad
    have hcomp := @Continuous.comp (ℝ × _ ) (Matrix d d ℂ × (d → ℂ)) ℝ _ _ _
      _ (fun z => hermitianQuad z.1 z.2) hq h
    exact hcomp
  have hnc (u : ℝ) : (Q u).radical = ⊥ := radical_scaled_pencil_space hH hHd hT s r u hrs
  have hl : IsLocallyConstant (fun u => sigPos (Q u)) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun u => @eventually_eq_sigPos ℝ V _ _ _ _ Q u hcont (hnc u)
  have heq := hl.apply_eq_of_preconnectedSpace (1 : ℝ) 0
  have h1 : B 1 = pencil H T r := by
    simp only [B, pencil, Complex.ofReal_one, one_smul, Complex.ofReal_sub, sub_smul]
    congr 1
    abel
  have h0 : B 0 = ((s - r : ℝ) : ℂ) • H := by simp [B]
  simpa only [Q, h1, h0] using heq

set_option maxHeartbeats 800000 in
private lemma sigPos_pencil_range_eventually_eq {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) (s : ℝ) :
    let W := (spectralRange T (s : ℂ)).restrictScalars ℝ
    ∀ᶠ r in 𝓝 s, sigPos ((hermitianQuad (pencil H T r)).restrict W) =
      sigPos ((hermitianQuad (pencil H T s)).restrict W) := by
  dsimp only
  let W := (spectralRange T (s : ℂ)).restrictScalars ℝ
  let Q (r : ℝ) := (hermitianQuad (pencil H T r)).restrict W
  change ∀ᶠ r in 𝓝 s, sigPos (Q r) = sigPos (Q s)
  have hcont : Continuous (fun z : ℝ × W => Q z.1 z.2) := by
    change Continuous (fun z : ℝ × W => hermitianQuad (pencil H T z.1) (z.2 : d → ℂ))
    have hb : Continuous (fun r : ℝ => pencil H T r) :=
      (continuous_pencil H).comp (continuous_const.prodMk continuous_id)
    have h : Continuous (fun z : ℝ × W => (pencil H T z.1, (z.2 : d → ℂ))) :=
      (hb.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have hq : Continuous (fun z : Matrix d d ℂ × (d → ℂ) => hermitianQuad z.1 z.2) :=
      continuous_hermitianQuad
    have hcomp := @Continuous.comp (ℝ × _ ) (Matrix d d ℂ × (d → ℂ)) ℝ _ _ _
      _ (fun z => hermitianQuad z.1 z.2) hq h
    exact hcomp
  exact @eventually_eq_sigPos ℝ W _ _ _ _ Q s hcont (radical_pencil_restrict_range hH hHd hT s)

private def signedMultiplicity (H T : Matrix d d ℂ) (s : ℝ) : ℤ :=
  let Q := (hermitianQuad H).restrict ((spectralSpace T (s : ℂ)).restrictScalars ℝ)
  (sigPos Q : ℤ) - sigNeg Q

/-- The jump of the positive inertia through a real eigenvalue is the signed
inertia on the whole generalized eigenspace. -/
private lemma pencilIndex_eq_jump_locally {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) (s : ℝ) :
    ∃ c : ℤ, ∀ᶠ r in 𝓝 s, r ≠ s →
      (pencilIndex H T r : ℤ) = c + (if r < s then signedMultiplicity H T s else 0) := by
  let V := (spectralSpace T (s : ℂ)).restrictScalars ℝ
  let W := (spectralRange T (s : ℂ)).restrictScalars ℝ
  let Q := (hermitianQuad H).restrict V
  let c := sigPos ((hermitianQuad (pencil H T s)).restrict W)
  refine ⟨(c : ℤ) + sigNeg Q, ?_⟩
  have hne := sigPos_pencil_range_eventually_eq hH hHd hT s
  filter_upwards [hne] with r hr hrs
  have hsplit := sigPos_pencil_split hH hT s r
  rw [sigPos_scaled_pencil_space hH hHd hT s r hrs] at hsplit
  change pencilIndex H T r = sigPos ((hermitianQuad (((s - r : ℝ) : ℂ) • H)).restrict V) +
    sigPos ((hermitianQuad (pencil H T r)).restrict W) at hsplit
  change sigPos ((hermitianQuad (pencil H T r)).restrict W) = c at hr
  rw [hermitianQuad_smul, hr] at hsplit
  change (pencilIndex H T r : ℤ) = (c : ℤ) + sigNeg Q +
    (if r < s then (sigPos Q : ℤ) - sigNeg Q else 0)
  change pencilIndex H T r = sigPos ((s - r) • Q) + c at hsplit
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · rw [sigPos_smul_of_pos _ (sub_pos.mpr hlt)] at hsplit
    rw [hsplit, if_pos hlt]
    omega
  · have heq : (s - r) • Q = (r - s) • (-Q) := by ext x; simp [sub_mul]
    rw [heq, sigPos_smul_of_pos _ (sub_pos.mpr hgt)] at hsplit
    rw [hsplit, if_neg hgt.not_gt]
    simp [add_comm]

end Pencil
end NormalizedCZ

namespace NormalizedCZ

open Set Filter MeasureTheory
open scoped Topology BigOperators

private def stepSum (S : Finset ℝ) (w : ℝ → ℤ) (r : ℝ) : ℤ :=
  ∑ s ∈ S, if r < s then w s else 0

/-- Removing the jumps of a function locally constant outside a finite set gives a
constant function there. The values at the finitely many jump points are immaterial. -/
private lemma eq_const_add_stepSum (S : Finset ℝ) (f w : ℝ → ℤ)
    (hreg : ∀ s ∉ S, ∀ᶠ r in 𝓝 s, f r = f s)
    (hjump : ∀ s ∈ S, ∃ c : ℤ, ∀ᶠ r in 𝓝 s, r ≠ s → f r = c + (if r < s then w s else 0)) :
    ∃ c : ℤ, ∀ r ∉ S, f r = c + stepSum S w r := by
  classical
  let diff : ℝ → ℤ := fun r => f r - stepSum S w r
  have hmain : ∀ s : ℝ, ∃ c : ℤ, ∀ᶠ r in 𝓝 s, r ∉ S → diff r = c := by
    intro s
    have htail (U : Finset ℝ) (hs : s ∉ U) : ∀ᶠ r in 𝓝 s, stepSum U w r = stepSum U w s := by
      have he : ∀ᶠ r in 𝓝 s, ∀ a ∈ U, (r < a ↔ s < a) := by
        rw [Filter.eventually_all_finset]
        intro a ha
        rcases lt_or_gt_of_ne (show s ≠ a from fun h => hs (h ▸ ha)) with hlt | hgt
        · filter_upwards [Iio_mem_nhds hlt] with r hr
          exact iff_of_true hr hlt
        · filter_upwards [Ioi_mem_nhds hgt] with r hr
          exact iff_of_false hr.not_gt hgt.not_gt
      filter_upwards [he] with r hr
      exact Finset.sum_congr rfl fun a ha => if_congr (hr a ha) rfl rfl
    by_cases hs : s ∈ S
    · obtain ⟨c, hc⟩ := hjump s hs
      refine ⟨c - stepSum (S.erase s) w s, ?_⟩
      filter_upwards [hc, htail (S.erase s) (Finset.notMem_erase s S)] with r hr ht hnot
      have hne : r ≠ s := fun h => hnot (h ▸ hs)
      have hsplit : stepSum S w r = (if r < s then w s else 0) + stepSum (S.erase s) w r :=
        (Finset.add_sum_erase _ _ hs).symm
      change f r - stepSum S w r = _
      rw [hr hne, hsplit, ht]
      abel
    · refine ⟨diff s, ?_⟩
      filter_upwards [hreg s hs, htail S hs] with r hr ht _
      simp only [diff, hr, ht]
  choose c hc using hmain
  have hloc : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    obtain ⟨U, hsub, hU, hUs⟩ := eventually_nhds_iff.mp (hc s)
    filter_upwards [hU.mem_nhds hUs] with r hr
    have hall := Filter.Eventually.and (hc r) (eventually_mem_set.mpr (hU.mem_nhds hr))
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a ∉ S ∧ a ∈ U ∧ diff a = c r := by
      have hl : {a | a ∈ U ∧ (a ∉ S → diff a = c r)} ∈ 𝓝 r :=
        hall.mono fun a ha => ⟨ha.2, ha.1⟩
      obtain ⟨O, hOsub, hO, hrO⟩ := mem_nhds_iff.mp hl
      have hfin : ¬ O.Finite := by
        intro hf
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO r hrO
        have hz := measure_mono hball (μ := (volume : Measure ℝ))
        rw [hf.measure_zero _, Real.volume_ball] at hz
        exact (not_le.mpr (by positivity : 0 < 2 * ε)) (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hz))
      obtain ⟨a, haO, haS⟩ := not_subset.mp (fun h : O ⊆ (S : Set ℝ) => hfin (S.finite_toSet.subset h))
      exact ⟨a, haS, (hOsub haO).1, (hOsub haO).2 haS⟩
    exact ha.2.2.symm.trans (hsub a ha.2.1 ha.1)
  refine ⟨c 0, fun r hr => ?_⟩
  have h := mem_of_mem_nhds (hc r) hr
  rw [hloc.apply_eq_of_preconnectedSpace r 0] at h
  change f r - stepSum S w r = _ at h
  omega

end NormalizedCZ

namespace NormalizedCZ
open Set Matrix QuadraticMap QuadraticForm Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Frobenius

section Integral
variable {d : Type*} [Fintype d] [DecidableEq d]

private def realRoots (T : Matrix d d ℂ) : Finset ℝ := (finite_realSpectrum T).toFinset

private lemma index_eq_stepSum {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) :
    ∃ c : ℤ, ∀ r ∉ realRoots T, (pencilIndex H T r : ℤ) =
      c + stepSum (realRoots T) (signedMultiplicity H T) r := by
  apply eq_const_add_stepSum
  · intro r hr
    have hr' : r ∉ realSpectrum T := by simpa [realRoots] using hr
    have hprod : Tendsto (fun s : ℝ => (T, s)) (𝓝 r) (𝓝 (T, r)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (hprod.eventually (eventually_eq_pencilIndex hH hHd hT hr')).mono
      fun s hs => congrArg Nat.cast hs
  · intro r _
    exact pencilIndex_eq_jump_locally hH hHd hT r

private def indexWeight (r : ℝ) : ℝ := (1 + r ^ 2)⁻¹

private def integratedIndex (H T : Matrix d d ℂ) : ℝ :=
  ∫ r : ℝ, (pencilIndex H T r : ℝ) * indexWeight r

set_option maxHeartbeats 600000 in
private lemma eventually_pencilIndex_atTop {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) : ∀ᶠ r : ℝ in atTop, pencilIndex H T r = sigNeg (hermitianQuad H) := by
  let B (u : ℝ) := (u : ℂ) • (H * T) - H
  let Q (u : ℝ) := hermitianQuad (B u)
  have hb : Continuous B := by unfold B; fun_prop
  have hq : Continuous (fun z : ℝ × (d → ℂ) => Q z.1 z.2) := by
    simp only [Q, hermitianQuad_apply, pairing, Matrix.mulVec, dotProduct, Pi.star_apply]
    fun_prop
  have hB₀ : B 0 = -H := by simp [B]
  have hnd : (Q 0).radical = ⊥ := by
    change (hermitianQuad (B 0)).radical = ⊥
    rw [hB₀]
    apply radical_hermitianQuad_eq_bot hH.neg
    rw [Matrix.det_neg]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℂ) ≠ 0)).pow _ |>.mul hHd
  have hloc := @eventually_eq_sigPos ℝ (d → ℂ) _ _ _ _ Q 0 hq hnd
  have heq := (tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually hloc
  filter_upwards [eventually_gt_atTop (0 : ℝ), heq] with r hr he
  have hmat : pencil H T r = (r : ℂ) • B r⁻¹ := by
    simp [pencil, B, mul_sub, smul_sub, smul_smul, hr.ne']
  unfold pencilIndex
  rw [hmat, hermitianQuad_smul, sigPos_smul_of_pos _ hr]
  change sigPos (Q r⁻¹) = _
  rw [he]
  change sigPos (hermitianQuad (B 0)) = _
  rw [hB₀, hermitianQuad_neg, sigPos_neg]

private lemma index_eq_stepSum_normalized {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) :
    ∀ r ∉ realRoots T, (pencilIndex H T r : ℤ) =
      (sigNeg (hermitianQuad H) : ℤ) + stepSum (realRoots T) (signedMultiplicity H T) r := by
  obtain ⟨c, hc⟩ := index_eq_stepSum hH hHd hT
  have hb : ∀ᶠ r : ℝ in atTop, ∀ s ∈ realRoots T, s < r :=
    (Filter.eventually_all_finset _).mpr (fun s _ => eventually_gt_atTop s)
  obtain ⟨r, hr, hb⟩ := ((eventually_pencilIndex_atTop hH hHd).and hb).exists
  have hconst := hc r (fun h => (hb r h).false)
  have hz : stepSum (realRoots T) (signedMultiplicity H T) r = 0 := by
    unfold stepSum
    exact Finset.sum_eq_zero fun s hs => if_neg (hb s hs).not_gt
  rw [hr, hz, add_zero] at hconst
  simpa only [hconst] using hc

private lemma ae_index_eq_of_steps {H T : Matrix d d ℂ} {c : ℤ}
    (hc : ∀ r ∉ realRoots T, (pencilIndex H T r : ℤ) =
      c + stepSum (realRoots T) (signedMultiplicity H T) r) :
    (fun r => (pencilIndex H T r : ℝ)) =ᵐ[(volume : Measure ℝ)] fun r =>
      (c : ℝ) + ∑ s ∈ realRoots T, (Iio s).indicator (fun _ => (signedMultiplicity H T s : ℝ)) r := by
  classical
  filter_upwards [(finite_realSpectrum T).countable.ae_notMem (volume : Measure ℝ)] with r hr
  have h := congrArg (fun z : ℤ => (z : ℝ)) (hc r (by simpa [realRoots] using hr))
  simpa [stepSum, Set.indicator, Int.cast_sum, Int.cast_ite] using h

private lemma weightIntegrable : Integrable indexWeight := integrable_inv_one_add_sq

private lemma aestronglyMeasurable_weightedIndex {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) :
    AEStronglyMeasurable (fun r => (pencilIndex H T r : ℝ) * indexWeight r) volume := by
  obtain ⟨c, hc⟩ := index_eq_stepSum hH hHd hT
  have hm : Measurable (fun r : ℝ => (c : ℝ) + ∑ s ∈ realRoots T,
        (Iio s).indicator (fun _ => (signedMultiplicity H T s : ℝ)) r) :=
    measurable_const.add (Finset.measurable_sum _ (fun _ _ => measurable_const.indicator measurableSet_Iio))
  exact (hm.aestronglyMeasurable.mul weightIntegrable.aestronglyMeasurable).congr
    ((ae_index_eq_of_steps hc).mul EventuallyEq.rfl).symm

private def selfAdjointSet (H : Matrix d d ℂ) : Set (Matrix d d ℂ) := {T | Tᴴ * H = H * T}

set_option maxHeartbeats 1000000 in
private lemma continuousOn_integratedIndex {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) : ContinuousOn (integratedIndex H) (selfAdjointSet H) := by
  intro T hT
  have hT' : Tᴴ * H = H * T := hT
  let l := 𝓝[selfAdjointSet H] T
  have : l.IsCountablyGenerated := by
    dsimp [l]
    have : FirstCountableTopology (Matrix d d ℂ) :=
      (inferInstance : FirstCountableTopology (d → d → ℂ))
    infer_instance
  let bound (r : ℝ) := (Module.finrank ℝ (d → ℂ) : ℝ) * indexWeight r
  change Tendsto (fun S => ∫ r : ℝ, (pencilIndex H S r : ℝ) * indexWeight r) l
    (𝓝 (∫ r : ℝ, (pencilIndex H T r : ℝ) * indexWeight r))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
    (weightIntegrable.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin (a := T) (s := selfAdjointSet H)] with S hS
    exact aestronglyMeasurable_weightedIndex hH hHd hS
  · exact Eventually.of_forall fun S => Eventually.of_forall fun r => by
      have hnon : 0 ≤ indexWeight r := by unfold indexWeight; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hnon)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast sigPos_le_finrank (hermitianQuad (pencil H S r))) hnon
  · filter_upwards [(finite_realSpectrum T).countable.ae_notMem (volume : Measure ℝ)] with r hr
    have hprod : Tendsto (fun S : Matrix d d ℂ => (S, r)) l (𝓝 (T, r)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    have h := hprod.eventually (eventually_eq_pencilIndex hH hHd hT' hr)
    apply tendsto_const_nhds.congr'
    exact h.mono fun S hS => by simp [hS]

private lemma integratedIndex_eq {H T : Matrix d d ℂ} (hH : H.IsHermitian)
    (hHd : IsUnit H.det) (hT : Tᴴ * H = H * T) :
    integratedIndex H T = (sigNeg (hermitianQuad H) : ℝ) * Real.pi +
      ∑ s ∈ realRoots T, (signedMultiplicity H T s : ℝ) * (Real.arctan s + Real.pi / 2) := by
  let c : ℤ := sigNeg (hermitianQuad H)
  have hc := index_eq_stepSum_normalized hH hHd hT
  let f (s r : ℝ) := (Iio s).indicator (fun r => (signedMultiplicity H T s : ℝ) * indexWeight r) r
  have hfi (s : ℝ) : Integrable (f s) :=
    (weightIntegrable.const_mul _).indicator measurableSet_Iio
  have heq : (fun r : ℝ => (pencilIndex H T r : ℝ) * indexWeight r) =ᵐ[volume]
      fun r => (c : ℝ) * indexWeight r + ∑ s ∈ realRoots T, f s r := by
    filter_upwards [ae_index_eq_of_steps hc] with r hr
    rw [hr, add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : r < s <;> simp [f, h]
  rw [integratedIndex, integral_congr_ae heq,
    integral_add (weightIntegrable.const_mul _) (integrable_finsetSum _ (fun s _ => hfi s)),
    integral_finsetSum _ (fun s _ => hfi s), integral_const_mul]
  rw [show (∫ r : ℝ, indexWeight r) = Real.pi from integral_univ_inv_one_add_sq]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  change (∫ r : ℝ, (Iio s).indicator (fun r => _ * indexWeight r) r) = _
  rw [integral_indicator measurableSet_Iio, integral_const_mul,
    ← integral_Iic_eq_integral_Iio]
  exact congrArg _ integral_Iic_inv_one_add_sq

end Integral
end NormalizedCZ

noncomputable section

open Set Filter Matrix
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexConjugate

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic canonicalJ)

local notation "J₀" => canonicalJ

private lemma complexify_mul {n : ℕ} (A B : GroupedRealMatrix n) :
    complexify (A * B) = complexify A * complexify B := by
  exact Matrix.map_mul (f := Complex.ofRealHom)

private lemma complexify_transpose {n : ℕ} (A : GroupedRealMatrix n) :
    (complexify A)ᴴ = complexify Aᵀ := by
  ext i j
  simp [complexify, Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma complexify_unit {n : ℕ} : complexify (1 : GroupedRealMatrix n) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [complexify, Matrix.one_apply, h]

private lemma complexify_neg {n : ℕ} (A : GroupedRealMatrix n) :
    complexify (-A) = -complexify A := by
  ext i j
  simp [complexify]

private lemma J_transpose (n : ℕ) : (J₀ n)ᵀ = -J₀ n := by
  simp [canonicalJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

private lemma J_sq (n : ℕ) : J₀ n * J₀ n = -(1 : GroupedRealMatrix n) := by
  simp only [canonicalJ, Matrix.fromBlocks_multiply, zero_mul, neg_mul, one_mul,
    add_zero, mul_neg, zero_add, mul_one, neg_zero]
  simpa only [Matrix.fromBlocks_neg, neg_zero] using
    congrArg Neg.neg (Matrix.fromBlocks_one (α := ℝ) (l := Fin n) (m := Fin n))

private def kreinMatrix (n : ℕ) : CMat n := (-Complex.I) • complexify (J₀ n)

private lemma kreinMatrix_conjTranspose (n : ℕ) : (kreinMatrix n)ᴴ = kreinMatrix n := by
  simp [kreinMatrix, Matrix.conjTranspose_smul, complexify_transpose, J_transpose,
    complexify_neg]

private lemma kreinMatrix_sq (n : ℕ) : kreinMatrix n * kreinMatrix n = 1 := by
  simp only [kreinMatrix, smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg,
    Complex.I_mul_I, ← complexify_mul, J_sq, complexify_neg, complexify_unit, neg_smul,
    one_smul, neg_neg]

private lemma continuousAt_matrix_inv {𝕜 d : Type*} [NontriviallyNormedField 𝕜] [Fintype d]
    [DecidableEq d] {M : Matrix d d 𝕜} (hM : M.det ≠ 0) :
    ContinuousAt (fun N : Matrix d d 𝕜 => N⁻¹) M := by
  have heq : (fun N : Matrix d d 𝕜 => N⁻¹) = fun N => N.det⁻¹ • N.adjugate := by
    ext N i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  exact (continuous_id.matrix_det.continuousAt.inv₀ hM).smul continuous_id.matrix_adjugate.continuousAt
private lemma continuous_complexify (n : ℕ) :
    Continuous (complexify : GroupedRealMatrix n → CMat n) := by
  exact continuous_pi fun i => continuous_pi fun j =>
    Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
private lemma omegaC_eq_dotProduct {n : ℕ} (v w : Coord n → ℂ) :
    omegaC v w = w ⬝ᵥ (complexify (J₀ n)) *ᵥ v := by
  have hvL (i : Fin n) : ((complexify (J₀ n)) *ᵥ v) (Sum.inl i) = -v (Sum.inr i) := by
    classical
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, complexify, canonicalJ,
      Matrix.neg_apply, Matrix.one_apply, apply_ite]
  have hvR (i : Fin n) : ((complexify (J₀ n)) *ᵥ v) (Sum.inr i) = v (Sum.inl i) := by
    classical
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, complexify, canonicalJ,
      Matrix.one_apply, apply_ite]
  unfold omegaC dotProduct
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hvL, hvR]
  ring

private lemma kreinPairing_eq_re {n : ℕ} (v w : Coord n → ℂ) :
    kreinPairing v w = (star w ⬝ᵥ kreinMatrix n *ᵥ v).re := by
  rw [kreinPairing, omegaC_eq_dotProduct]
  simp only [kreinMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  rfl
end QAlgorithms.Papers.Independent.Gap50repair.P01

noncomputable section

open Set
open scoped Matrix.Norms.Frobenius

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)

private def turn (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private lemma integral_sub_of_turn_eq {x y : ℝ} (h : turn x = turn y) :
    ∃ k : ℤ, x - y = (k : ℝ) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨k, ?_⟩
  have hδ : (2 * (Real.pi : ℂ) * Complex.I) * ((x : ℂ) - y - (k : ℂ)) = 0 := by
    linear_combination hk
  have hn : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hδ' := congrArg Complex.re ((mul_eq_zero.mp hδ).resolve_left hn)
  simpa using (sub_eq_zero.mp (show x - y - (k : ℝ) = 0 by simpa using hδ'))

private lemma eq_of_continuous_integral_of_eq {s : Set ℝ} (hs : IsPreconnected s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) (hint : ∀ t ∈ s, ∃ k : ℤ, f t = (k : ℝ))
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have no_lt : ∀ {u v : ℝ}, u ∈ s → v ∈ s → ¬ f u < f v := by
    intro u v hu hv hlt
    obtain ⟨a, ha⟩ := hint u hu
    obtain ⟨b, hb⟩ := hint v hv
    have hab : a + 1 ≤ b := Int.add_one_le_iff.mpr (by exact_mod_cast (ha ▸ hb ▸ hlt))
    have hz : (a : ℝ) + 1 / 2 ∈ Icc (f u) (f v) := by
      have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      rw [ha, hb]
      constructor <;> linarith
    obtain ⟨w, hw, hwval⟩ := hs.intermediate_value hu hv hf hz
    obtain ⟨c, hc⟩ := hint w hw
    have hcast : (c : ℝ) = a + 1 / 2 := hc.symm.trans hwval
    have hac : a < c := by exact_mod_cast (show (a : ℝ) < c by linarith)
    have hgap : (a : ℝ) + 1 ≤ c := by exact_mod_cast (Int.add_one_le_iff.mpr hac)
    linarith
  exact le_antisymm (le_of_not_gt (no_lt hy hx)) (le_of_not_gt (no_lt hx hy))

private lemma windingLift_unique {f : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) {j k : ℤ}
    (hj : IsWindingLift f T j) (hk : IsWindingLift f T k) : j = k := by
  obtain ⟨a, hac, ha0, haT, ha⟩ := hj
  obtain ⟨b, hbc, hb0, hbT, hb⟩ := hk
  have h := eq_of_continuous_integral_of_eq isPreconnected_Icc (hac.sub hbc)
    (fun t ht => integral_sub_of_turn_eq ((ha t ht).symm.trans (hb t ht)))
    (right_mem_Icc.mpr hT) (left_mem_Icc.mpr hT)
  change a T - b T = a 0 - b 0 at h
  rw [haT, hbT, ha0, hb0, sub_self] at h
  exact_mod_cast (sub_eq_zero.mp h)

private lemma winding_eq_of_lift {f : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) {k : ℤ}
    (hk : IsWindingLift f T k) : winding f T = k := by
  have hex : ∃ j, IsWindingLift f T j := ⟨k, hk⟩
  unfold winding
  rw [dif_pos hex]
  exact windingLift_unique hT (Classical.choose_spec hex) hk
end QAlgorithms.Papers.Independent.Gap50repair.P01

noncomputable section

open Set
open scoped BigOperators ComplexConjugate Matrix.Norms.Frobenius

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)

private def phaseTurn (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private def circleSpectrum {n : ℕ} (A : GroupedRealMatrix n) : Finset ℂ :=
  (eigenvalues A).filter (fun z => ‖z‖ = 1 ∧ z ≠ 1 ∧ z ≠ -1)

/-- The circle argument cut at the missing eigenvalue `1`, centered at `-1`. -/
private def centeredArg (z : ℂ) : ℝ := Complex.arg (-z)

private def spectralPhase {n : ℕ} (A : GroupedRealMatrix n) : ℝ :=
  ∑ z ∈ circleSpectrum A, (kreinPositive A z / 2 : ℕ) * centeredArg z / Real.pi

private lemma exp_centeredArg {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * (centeredArg z : ℂ)) = -z := by
  simpa [centeredArg, hz, mul_comm] using Complex.norm_mul_exp_arg_mul_I (-z)

private lemma turn_add (x y : ℝ) : phaseTurn (x + y) = phaseTurn x * phaseTurn y := by
  simp only [phaseTurn, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma turn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phaseTurn (∑ i ∈ s, f i) = ∏ i ∈ s, phaseTurn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phaseTurn]
  | @insert a s hnot ih => rw [Finset.sum_insert hnot, Finset.prod_insert hnot, turn_add, ih]

private lemma turn_arg_factor {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    phaseTurn ((k : ℝ) * centeredArg z / Real.pi) = (z ^ k) ^ 2 := by
  unfold phaseTurn
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (k * (centeredArg z : ℂ) / (Real.pi : ℂ)) =
      (k : ℂ) * (2 * (Complex.I * (centeredArg z : ℂ))) := by
    field_simp
  rw [harg, Complex.exp_nat_mul, two_mul, Complex.exp_add, exp_centeredArg hz]
  rw [← _root_.sq, neg_sq, ← pow_mul, Nat.mul_comm 2 k, pow_mul]

private lemma spectralRotation_sq_eq_turn_phase {n : ℕ} (A : GroupedRealMatrix n) :
    spectralRotation A ^ 2 = phaseTurn (spectralPhase A) := by
  classical
  rw [spectralPhase, turn_sum]
  unfold spectralRotation
  rw [mul_pow, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
  simp only [neg_one_sq, one_pow, one_mul]
  change (∏ z ∈ circleSpectrum A, z ^ (kreinPositive A z / 2)) ^ 2 = _
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro z hz
  have hz' := (Finset.mem_filter.mp hz).2.1
  exact (turn_arg_factor hz' _).symm

private lemma mem_eigenvalues_diagonal {n : ℕ} (d : Coord n → ℝ) {z : ℂ}
    (hz : z ∈ eigenvalues (Matrix.diagonal d)) : ∃ i, z = (d i : ℂ) := by
  classical
  have hdiag : complexify (Matrix.diagonal d) = Matrix.diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [complexify]
    · simp [complexify, Matrix.diagonal_apply_ne _ h]
  have hroot := (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hz)).2
  rw [Polynomial.IsRoot.def, hdiag, Matrix.charpoly_diagonal, Polynomial.eval_prod] at hroot
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hroot
  use i
  simpa [sub_eq_zero] using hi

private lemma spectralPhase_diagonal {n : ℕ} (d : Coord n → ℝ) :
    spectralPhase (Matrix.diagonal d) = 0 := by
  classical
  unfold spectralPhase
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨hzroot, hznorm, hzne, hzne'⟩ := Finset.mem_filter.mp hz
  obtain ⟨i, hi⟩ := mem_eigenvalues_diagonal d hzroot
  rw [hi, Complex.norm_real, Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hznorm
  rcases hznorm with h | h
  · exact (hzne (by simp [hi, h])).elim
  · exact (hzne' (by simp [hi, h])).elim

private lemma spectralPhase_wPlus (n : ℕ) : spectralPhase (wPlus n) = 0 := by
  rw [wPlus, ← Matrix.diagonal_one, Matrix.diagonal_neg]
  exact spectralPhase_diagonal _

private lemma spectralPhase_wMinus (n : ℕ) : spectralPhase (wMinus n) = 0 :=
  spectralPhase_diagonal _

end QAlgorithms.Papers.Independent.Gap50repair.P01
namespace NormalizedCZ
open Set Matrix QuadraticMap QuadraticForm
open scoped BigOperators ComplexConjugate Matrix.Norms.Frobenius

section Parity
variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma pairing_unitary_congr (H : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ)
    (v : d → ℂ) : hermitianQuad (Unitary.conjStarAlgAut ℂ _ U H) ((Matrix.UnitaryGroup.toLinearEquiv U) v) =
    hermitianQuad H v := by
  have hU : (U.val)ᴴ * U.val = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Unitary.star_mul_self_of_mem U.property)
  simp only [hermitianQuad_apply]
  change (pairing (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) U H) (U.val *ᵥ v) (U.val *ᵥ v)).re = _
  rw [pairing_apply_mulVec, pairing_mulVec_apply, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose]
  simp only [mul_assoc, hU, mul_one, ← mul_assoc U.valᴴ U.val, one_mul]

private lemma sigPos_diag_hermitian_even (w : d → ℝ) :
    Even (sigPos (hermitianQuad (Matrix.diagonal (fun i => (w i : ℂ))))) := by
  let e₁ : (d → ℂ) ≃ₗ[ℝ] d → ℝ × ℝ := LinearEquiv.piCongrRight (fun _ => Complex.equivRealProdLm)
  let e₂ : (d → ℝ × ℝ) ≃ₗ[ℝ] (d → ℝ) × (d → ℝ) := {
    toFun := fun x => (fun i => (x i).1, fun i => (x i).2)
    invFun := fun x i => (x.1 i, x.2 i)
    left_inv := by intro x; funext i; exact Prod.eta _
    right_inv := by intro x; exact Prod.eta _
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let Q := weightedSumSquares ℝ w
  have hiso : Equivalent (hermitianQuad (Matrix.diagonal (fun i => (w i : ℂ)))) (Q.prod Q) :=
    ⟨{ toLinearEquiv := e₁.trans e₂
       map_app' := fun v => by
        change Q.prod Q ((e₁.trans e₂) v) = _
        have hcoords : (e₁.trans e₂) v = ((fun i => (v i).re), (fun i => (v i).im)) := rfl
        rw [hcoords, prod_apply]
        simp only [Q, weightedSumSquares_apply, smul_eq_mul]
        rw [← Finset.sum_add_distrib, hermitianQuad_apply, pairing]
        simp only [Matrix.mulVec_diagonal, dotProduct, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hnorm := Complex.normSq_eq_conj_mul_self (z := v i)
        change _ = (conj (v i) * ((w i : ℂ) * v i)).re
        rw [show conj (v i) * ((w i : ℂ) * v i) = (w i : ℂ) * (conj (v i) * v i) by ring,
          ← hnorm]
        simp [Complex.mul_re, Complex.normSq_apply]
        ring }⟩
  rw [hiso.sigPos_eq, sigPos_prod]
  exact ⟨_, rfl⟩

private lemma sigPos_hermitian_even {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    Even (sigPos (hermitianQuad H)) := by
  have hs := hH.spectral_theorem
  let U := hH.eigenvectorUnitary
  let B : Matrix d d ℂ := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  have he : Equivalent (hermitianQuad B) (hermitianQuad H) := ⟨{
    toLinearEquiv := (Matrix.UnitaryGroup.toLinearEquiv U).restrictScalars ℝ
    map_app' := fun v => by
      change hermitianQuad H ((Matrix.UnitaryGroup.toLinearEquiv U) v) = _
      rw [hs]
      exact pairing_unitary_congr B U v }⟩
  rw [← he.sigPos_eq]
  exact sigPos_diag_hermitian_even _

omit [DecidableEq d] in
private lemma sigPos_hermitian_restrict_even {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (V : Submodule ℂ (d → ℂ)) :
    Even (sigPos ((hermitianQuad H).restrict (V.restrictScalars ℝ))) := by
  let ι := Fin (Module.finrank ℂ V)
  let e : V ≃ₗ[ℂ] ι → ℂ := (Module.finBasis ℂ V).equivFun
  let F := LinearMap.toMatrix' (V.subtype.comp e.symm.toLinearMap)
  let B := Fᴴ * H * F
  have hB : B.IsHermitian := by
    change Bᴴ = B
    simpa only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq] using
      (Matrix.mul_assoc Fᴴ H F).symm
  let er : (V.restrictScalars ℝ) ≃ₗ[ℝ] ι → ℂ :=
    ((Submodule.restrictScalarsEquiv ℝ ℂ (d → ℂ) V).trans e).restrictScalars ℝ
  have he : Equivalent ((hermitianQuad H).restrict (V.restrictScalars ℝ)) (hermitianQuad B) :=
    ⟨{ toLinearEquiv := er
       map_app' := fun v => by
        change (pairing B (er v) (er v)).re = (pairing H v.val v.val).re
        have hv : F *ᵥ er v = v.val := by
          rw [← Matrix.toLin'_apply]
          simp [F, er]
          rfl
        unfold B
        rw [Matrix.mul_assoc]
        change ((star (er v)) ⬝ᵥ (Fᴴ * (H * F)) *ᵥ er v).re = _
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
          ← Matrix.mulVec_mulVec, hv]
        rfl }⟩
  rw [he.sigPos_eq]
  exact sigPos_hermitian_even hB

end Parity
end NormalizedCZ

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open NormalizedCZ Set Filter Matrix QuadraticMap QuadraticForm
open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)
open scoped Matrix.Norms.Frobenius ComplexConjugate Topology BigOperators
private def circleCayley (z : ℂ) : ℂ := Complex.I * (z + 1) / (z - 1)

private def circleUncayley (s : ℝ) : ℂ := ((s : ℂ) + Complex.I) / ((s : ℂ) - Complex.I)

private lemma real_sub_I_ne_zero (s : ℝ) : (s : ℂ) - Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him

private lemma circleUncayley_ne_one (s : ℝ) : circleUncayley s ≠ 1 := by
  intro h
  have hx := (div_eq_iff (real_sub_I_ne_zero s)).mp h
  have him := congrArg Complex.im hx
  norm_num at him

private lemma circleUncayley_unit (s : ℝ) : ‖circleUncayley s‖ = 1 := by
  have he : Complex.normSq ((s : ℂ) + Complex.I) = Complex.normSq ((s : ℂ) - Complex.I) := by
    simp [Complex.normSq_apply]
  have he' : ‖(s : ℂ) + Complex.I‖ = ‖(s : ℂ) - Complex.I‖ := by
    simp only [Complex.normSq_eq_norm_sq] at he
    nlinarith [norm_nonneg ((s : ℂ) + Complex.I), norm_nonneg ((s : ℂ) - Complex.I)]
  rw [circleUncayley, norm_div, he', div_self (norm_ne_zero_iff.mpr (real_sub_I_ne_zero s))]

private lemma circleCayley_circleUncayley (s : ℝ) : circleCayley (circleUncayley s) = s := by
  unfold circleCayley
  have hd := sub_ne_zero.mpr (circleUncayley_ne_one s)
  apply (div_eq_iff hd).mpr
  unfold circleUncayley
  field_simp [real_sub_I_ne_zero]
  ring

private lemma circleCayley_real {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ((circleCayley z).re : ℂ) = circleCayley z := by
  have hzz : z * conj z = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  have hconj : conj (circleCayley z) = circleCayley z := by
    unfold circleCayley
    have hd : z - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hc : conj z - 1 ≠ 0 := by
      rw [← map_one (starRingEnd ℂ), ← map_sub]
      exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).2 hd
    simp only [map_div₀, map_mul, map_add, map_one, map_sub, Complex.conj_I]
    field_simp [hd, hc]
    linear_combination (-2) * hzz
  apply Complex.ext
  · simp
  · have h := congrArg Complex.im hconj
    simp at h
    simp
    linarith

private lemma circleUncayley_circleCayley {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    circleUncayley (circleCayley z).re = z := by
  unfold circleUncayley
  apply (div_eq_iff (real_sub_I_ne_zero _)).mpr
  rw [circleCayley_real hz hne]
  unfold circleCayley
  field_simp [sub_ne_zero.mpr hne]
  ring

private lemma centeredArg_circleUncayley (s : ℝ) :
    centeredArg (circleUncayley s) = -(2 * Real.arctan s) := by
  have hden : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
  have h := Real.cos_sq_arctan s
  have hcos : Real.cos (-(2 * Real.arctan s)) = (1 - s ^ 2) / (1 + s ^ 2) := by
    rw [Real.cos_neg, Real.cos_two_mul, h]
    field_simp
    ring
  have hsin : Real.sin (-(2 * Real.arctan s)) = -(2 * s / (1 + s ^ 2)) := by
    rw [Real.sin_neg, Real.sin_two_mul, ← neg_inj, Real.sin_arctan, Real.cos_arctan]
    have hsq : (√(1 + s ^ 2)) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have hsq' : √(1 + s ^ 2) ≠ 0 := by positivity
    field_simp [hsq', hden]
    linear_combination (-s) * hsq
  have hex : Complex.cos ((-(2 * Real.arctan s) : ℝ) : ℂ) +
      Complex.sin ((-(2 * Real.arctan s) : ℝ) : ℂ) * Complex.I = -circleUncayley s := by
    apply Complex.ext <;>
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, add_zero, zero_add,
        hcos, hsin, Complex.neg_re, Complex.neg_im, circleUncayley, Complex.div_re, Complex.div_im,
        Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.normSq_apply] <;>
      ring_nf
  unfold centeredArg
  rw [← hex, Complex.arg_cos_add_sin_mul_I]
  have hθ := Real.arctan_mem_Ioo s
  constructor <;> linarith [hθ.1, hθ.2]

end QAlgorithms.Papers.Independent.Gap50repair.P01
namespace NormalizedCZ

open Set Filter Matrix QuadraticMap QuadraticForm
open scoped Matrix.Norms.Frobenius ComplexConjugate Topology BigOperators

section Symmetry
variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma mem_realRoots_iff (T : Matrix d d ℂ) (s : ℝ) :
    s ∈ realRoots T ↔ Module.End.HasEigenvalue (toLin' T) (s : ℂ) := by
  rw [realRoots, Set.Finite.mem_toFinset, Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  let e : Matrix d d ℂ ≃ₐ[ℂ] Module.End ℂ (d → ℂ) := Matrix.toLinAlgEquiv'
  have he : toLin' T - (s : ℂ) • 1 = e (T - (s : ℂ) • 1) := by
    change e T - (s : ℂ) • 1 = _
    rw [map_sub, map_smul, map_one]
  rw [he, ne_eq, LinearMap.ker_eq_bot]
  change (pencil 1 T s).det = 0 ↔ ¬ Function.Injective ((T - (s : ℂ) • 1).mulVec)
  rw [pencil, one_mul, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_ne_iff]

private lemma unit_of_not_mem_realRoots (T : Matrix d d ℂ) {s : ℝ}
    (hs : s ∉ realRoots T) : spectralSpace T (s : ℂ) = ⊥ := by
  have hker : (Module.End.eigenspace (toLin' T) (s : ℂ)) = ⊥ := by
    simpa [mem_realRoots_iff, Module.End.hasEigenvalue_iff] using hs
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv
  have hlin : Function.Injective (toLin' T - (s : ℂ) • 1 : Module.End ℂ (d → ℂ)) :=
    LinearMap.ker_eq_bot.mp (by simpa [Module.End.eigenspace_def] using hker)
  have he := hk.trans (LinearMap.map_zero ((toLin' T - (s : ℂ) • 1 : Module.End ℂ (d → ℂ)) ^ k)).symm
  rw [Module.End.pow_apply, Module.End.pow_apply] at he
  exact (hlin.iterate k) he

omit [DecidableEq d] in
private lemma pairing_conj_both (H : Matrix d d ℂ) (v w : d → ℂ) :
    pairing (H.map star) (star v) (star w) = star (pairing H v w) := by
  simp [pairing, Matrix.mulVec, dotProduct, Pi.star_apply, mul_comm]

omit [DecidableEq d] in
private lemma star_mulVec_eq (T : Matrix d d ℂ) (v : d → ℂ) :
    star (T *ᵥ v) = T.map star *ᵥ star v := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.star_apply]
end Symmetry
end NormalizedCZ

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open NormalizedCZ Set Matrix QuadraticMap QuadraticForm
open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)
open scoped Matrix.Norms.Frobenius ComplexConjugate Topology BigOperators

private lemma kreinMatrix_unit (n : ℕ) : IsUnit (kreinMatrix n).det :=
  Matrix.isUnit_det_of_right_inverse (kreinMatrix_sq n)

private lemma star_kreinMatrix (n : ℕ) : (kreinMatrix n).map star = -kreinMatrix n := by
  ext i j
  simp [kreinMatrix, complexify]

private lemma generalizedSpace_eq_spectralSpace {n : ℕ} (A : GroupedRealMatrix n) (z : ℂ) :
    generalizedSpace A z = spectralSpace (complexify A) z := by
  rw [spectralSpace, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.genEigenspace_nat]
  have hdim : Module.finrank ℂ (Coord n → ℂ) = 2 * n := by simp [Fintype.card_sum, two_mul]
  rw [hdim]
  rfl

private lemma eigenvalues_iff_genSpace {n : ℕ} (A : GroupedRealMatrix n) (z : ℂ) :
    z ∈ eigenvalues A ↔ generalizedSpace A z ≠ ⊥ := by
  rw [generalizedSpace_eq_spectralSpace]
  let F : Module.End ℂ (Coord n → ℂ) := Matrix.toLin' (complexify A)
  have hroot : z ∈ eigenvalues A ↔ F.HasEigenvalue z := by
    rw [eigenvalues, Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
      Module.End.hasEigenvalue_iff_isRoot_charpoly, show F = toLin' (complexify A) from rfl,
      Matrix.charpoly_toLin']
  rw [hroot]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff] at hv
    intro he
    have hmem := Module.End.eigenspace_le_maxGenEigenspace hv.1
    change v ∈ spectralSpace (complexify A) z at hmem
    rw [he, Submodule.mem_bot] at hmem
    exact hv.2 hmem
  · by_contra hn
    rw [Module.End.hasEigenvalue_iff, not_ne_iff] at hn
    apply h
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace F z v).mp hv
    have hinj : Function.Injective (F - z • (1 : Module.End ℂ (Coord n → ℂ))) :=
      LinearMap.ker_eq_bot.mp (by simpa [Module.End.eigenspace_def] using hn)
    have he := hk.trans (LinearMap.map_zero ((F - z • 1) ^ k)).symm
    rw [Module.End.pow_apply, Module.End.pow_apply] at he
    exact (hinj.iterate k) he

private lemma realRoots_iff_genSpace {d : Type*} [Fintype d] [DecidableEq d]
    (T : Matrix d d ℂ) (s : ℝ) : s ∈ realRoots T ↔ spectralSpace T (s : ℂ) ≠ ⊥ := by
  constructor
  · intro h he
    obtain ⟨v, hv⟩ := (mem_realRoots_iff T s |>.mp h).exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff] at hv
    have hmem := Module.End.eigenspace_le_maxGenEigenspace hv.1
    change v ∈ spectralSpace T (s : ℂ) at hmem
    rw [he, Submodule.mem_bot] at hmem
    exact hv.2 hmem
  · contrapose!
    exact unit_of_not_mem_realRoots T

private lemma sigPos_eq_kreinPositive {n : ℕ} (A : GroupedRealMatrix n) (z : ℂ) :
    sigPos ((hermitianQuad (kreinMatrix n)).restrict ((generalizedSpace A z).restrictScalars ℝ)) =
      kreinPositive A z := by
  classical
  rw [sigPos_congr_restrict]
  have hdim : Module.finrank ℝ (Coord n → ℂ) = 4 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [Fintype.card_sum]
    omega
  rw [hdim]
  unfold kreinPositive
  have hq (v : Coord n → ℂ) : hermitianQuad (kreinMatrix n) v =
      (omegaC v (fun i => star (v i))).im := (kreinPairing_eq_re v v).symm
  let W := (generalizedSpace A z).restrictScalars ℝ
  have heq := congrArg (fun q : (Coord n → ℂ) → ℝ =>
    ((Finset.range (4 * n + 1)).filter (fun d => ∃ U : Submodule ℝ (Coord n → ℂ),
        U ≤ W ∧ Module.finrank ℝ U = d ∧ ∀ u ∈ U, u ≠ 0 → 0 < q u)).sup id) (funext hq)
  exact heq
private lemma kreinPositive_even {n : ℕ} (A : GroupedRealMatrix n) (z : ℂ) :
    Even (kreinPositive A z) := by
  rw [← sigPos_eq_kreinPositive]
  exact sigPos_hermitian_restrict_even (kreinMatrix_conjTranspose n) _

end QAlgorithms.Papers.Independent.Gap50repair.P01


noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius

namespace QAlgorithms.Papers.Independent.Gap50repair.P01
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic canonicalJ)

private lemma j_eq_canonicalJ (n : ℕ) : jMatrix n = canonicalJ n := by
  simp [jMatrix, omegaMatrix, canonicalJ, Matrix.fromBlocks_neg]

private lemma j_sq (n : ℕ) : jMatrix n * jMatrix n = -(1 : GroupedRealMatrix n) := by
  simp only [j_eq_canonicalJ, canonicalJ, Matrix.fromBlocks_multiply, zero_mul, neg_mul,
    one_mul, add_zero, mul_neg, zero_add, mul_one, neg_zero]
  simpa only [Matrix.fromBlocks_neg, neg_zero] using
    congrArg Neg.neg (Matrix.fromBlocks_one (α := ℝ) (l := Fin n) (m := Fin n))

private lemma j_transpose (n : ℕ) : (jMatrix n)ᵀ = -jMatrix n := by
  simp [j_eq_canonicalJ, canonicalJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

private lemma complexLinearPart_commutes {n : ℕ} (A : GroupedRealMatrix n) :
    CommutesWithComplexStructure (complexLinearPart A) := by
  simp only [CommutesWithComplexStructure, complexLinearPart, smul_mul_assoc,
    mul_smul_comm, sub_mul, mul_sub, mul_assoc, j_sq, mul_neg, mul_one, sub_neg_eq_add]
  rw [← mul_assoc (jMatrix n) (jMatrix n), j_sq, neg_mul, one_mul, add_comm, sub_neg_eq_add]

private lemma complexLinearPart_det_ne_zero {n : ℕ} (A : GroupedRealMatrix n)
    (hA : IsSymplectic A) : (complexLinearPart A).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv, hCv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [complexLinearPart, Matrix.smul_mulVec, smul_eq_zero] at hCv
  have hker : (A - jMatrix n * A * jMatrix n) *ᵥ v = 0 :=
    hCv.resolve_left (by norm_num)
  have hAV : A *ᵥ v = jMatrix n *ᵥ (A *ᵥ (jMatrix n *ᵥ v)) := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hker
    simpa only [← Matrix.mulVec_mulVec] using hker
  have hJAV : jMatrix n *ᵥ (A *ᵥ v) = -(A *ᵥ (jMatrix n *ᵥ v)) := by
    rw [hAV, Matrix.mulVec_mulVec, j_sq, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hform : Aᵀ * jMatrix n * A = jMatrix n := by
    rw [j_eq_canonicalJ]
    exact hA
  have hpair (u w : Coord n → ℝ) :
      (A *ᵥ u) ⬝ᵥ (jMatrix n *ᵥ (A *ᵥ w)) = u ⬝ᵥ (jMatrix n *ᵥ w) := by
    rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hform]
  have hvpos : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr hv
  have hApos : 0 ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg (A *ᵥ v)
  have he := hpair v (jMatrix n *ᵥ v)
  rw [← neg_eq_iff_eq_neg.mpr hJAV, Matrix.mulVec_neg, Matrix.mulVec_mulVec, j_sq,
    Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg] at he
  rw [Matrix.mulVec_mulVec, j_sq, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg] at he
  linarith

private lemma action_det_ne_zero {n : ℕ} (B : GroupedRealMatrix n)
    (hB : CommutesWithComplexStructure B) (hdet : B.det ≠ 0) : complexActionDet B ≠ 0 := by
  classical
  intro hc
  obtain ⟨z, hz, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hc
  let x (i : Fin n) := (z i).re
  let y (i : Fin n) := (z i).im
  let v : Coord n → ℝ := Sum.elim x y
  have hdecomp : fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ = B :=
    Matrix.fromBlocks_toBlocks _
  have hb : CommutesWithComplexStructure
      (fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂) := by rwa [hdecomp]
  have hb' := (complex_linearity_blocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂)
  obtain ⟨hD, hC⟩ := hb'.1.mp hb
  have hmul := hb'.2 hD hC x y
  rw [hdecomp, show (fun i => (x i : ℂ) + Complex.I * (y i : ℂ)) = z by
    funext i
    exact Complex.ext (by simp [x, y]) (by simp [x, y])] at hmul
  have hlin : B *ᵥ v = 0 := by
    ext i
    cases i with
    | inl i => simpa using congrArg (fun w : Fin n → ℂ => (w i).re) (hmul.trans hzero)
    | inr i => simpa using congrArg (fun w : Fin n → ℂ => (w i).im) (hmul.trans hzero)
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, fun hv => hz (by
    funext i
    apply Complex.ext
    · simpa [v, x] using congrFun hv (Sum.inl i)
    · simpa [v, y] using congrFun hv (Sum.inr i)), hlin⟩)

private lemma part_invertible {n : ℕ} (A : GroupedRealMatrix n) (hA : IsSymplectic A) :
    (complexLinearPart A).det ≠ 0 ∧ complexActionDet (complexLinearPart A) ≠ 0 :=
  ⟨complexLinearPart_det_ne_zero A hA, action_det_ne_zero _ (complexLinearPart_commutes A)
    (complexLinearPart_det_ne_zero A hA)⟩

end QAlgorithms.Papers.Independent.Gap50repair.P01

open Set Filter Matrix QuadraticMap QuadraticForm
open scoped BigOperators ComplexConjugate Matrix.Norms.Frobenius Topology

namespace NormalizedCZ

variable {d : Type*} [Fintype d] [DecidableEq d]

private def matrixCayley (M : Matrix d d ℂ) : Matrix d d ℂ :=
  Complex.I • ((M + 1) * (M - 1)⁻¹)

private lemma matrixCayley_selfAdjoint {H M : Matrix d d ℂ}
    (_hH : H.IsHermitian) (hM : Mᴴ * H * M = H) (hcut : (M - 1).det ≠ 0) :
    (matrixCayley M)ᴴ * H = H * matrixCayley M := by
  let D := M - 1
  let B := M + 1
  have hD : D * D⁻¹ = 1 := D.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hcut)
  have hDt : (D⁻¹)ᴴ * Dᴴ = 1 := by simpa using congrArg Matrix.conjTranspose hD
  have hkey : Bᴴ * H * D = -(Dᴴ * H * B) := by
    dsimp only [D, B]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    noncomm_ring [hM]
  have hleft : (D⁻¹)ᴴ * (Bᴴ * H * D) * D⁻¹ = (D⁻¹)ᴴ * Bᴴ * H := by
    simp only [mul_assoc, hD, mul_one]
  have hright : (D⁻¹)ᴴ * (-(Dᴴ * H * B)) * D⁻¹ = -(H * (B * D⁻¹)) := by
    rw [mul_neg, neg_mul, ← mul_assoc _ _ D⁻¹]
    simp only [← mul_assoc, hDt, one_mul]
  have hh := congrArg (fun X => (D⁻¹)ᴴ * X * D⁻¹) hkey
  rw [hleft, hright] at hh
  change (Complex.I • (B * D⁻¹))ᴴ * H = H * Complex.I • (B * D⁻¹)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, smul_mul_assoc, mul_smul_comm,
    Complex.star_def, Complex.conj_I, hh, neg_smul, smul_neg, neg_neg]

private lemma matrixCayley_genSpace (M : Matrix d d ℂ) (hcut : (M - 1).det ≠ 0)
    (z : ℂ) (hz : z ≠ 1) :
    spectralSpace (matrixCayley M) (Complex.I * (z + 1) / (z - 1)) = spectralSpace M z := by
  let e : Matrix d d ℂ ≃ₐ[ℂ] Module.End ℂ (d → ℂ) := Matrix.toLinAlgEquiv'
  let a := e M
  let b := e ((M - 1)⁻¹)
  let D := e (M - 1)
  have hu : IsUnit (M - 1).det := isUnit_iff_ne_zero.mpr hcut
  have hbd : b * D = 1 := by simp only [b, D, ← map_mul, Matrix.nonsing_inv_mul _ hu, map_one]
  have hdb : D * b = 1 := by simp only [b, D, ← map_mul, Matrix.mul_nonsing_inv _ hu, map_one]
  have hd : D = a - 1 := by simp [D, a]
  have hcomm : Commute (a - z • 1) b := by
    have hab : Commute a b := by
      rw [show a = D + 1 by rw [hd, sub_add_cancel]]
      exact (show Commute D b from hdb.trans hbd.symm).add_left (Commute.one_left b)
    exact hab.sub_left ((Commute.one_left b).smul_left z)
  have hC : toLin' (matrixCayley M) = Complex.I • ((a + 1) * b) := by
    change e (Complex.I • ((M + 1) * (M - 1)⁻¹)) = _
    simp [a, b]
  let u := Complex.I * (z + 1) / (z - 1)
  let c := Complex.I - u
  have hcoeff : Complex.I + u = -(c * z) := by
    dsimp [c, u]
    field_simp [sub_ne_zero.mpr hz]
    ring
  have hc : c ≠ 0 := by
    intro hc
    rw [hc, zero_mul, neg_zero, ← sub_eq_zero.mp hc] at hcoeff
    have him := congrArg Complex.im hcoeff
    norm_num at him
  have hmul : toLin' (matrixCayley M) - u • 1 = c • (b * (a - z • 1)) := by
    have haux : toLin' (matrixCayley M) - u • 1 = (Complex.I • (a + 1) - u • D) * b := by
      rw [hC, sub_mul, smul_mul_assoc, smul_mul_assoc, hdb]
    rw [haux, hd, smul_add, smul_sub]
    have comb : Complex.I • a + Complex.I • (1 : Module.End ℂ _) -
        (u • a - u • 1) = c • (a - z • 1) := by
      rw [smul_sub, smul_smul, sub_eq_add_neg (c • a), ← neg_smul, ← hcoeff, add_smul]
      rw [show c • a = Complex.I • a - u • a from sub_smul Complex.I u a]
      abel
    rw [comb, smul_mul_assoc, hcomm.eq]
  simp only [spectralSpace, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.genEigenspace_nat]
  let k := Module.finrank ℂ (d → ℂ)
  change ((toLin' (matrixCayley M) - u • 1) ^ k).ker = ((a - z • 1) ^ k).ker
  rw [hmul, smul_pow, hcomm.symm.mul_pow]
  have hker : (b ^ k).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    have hleft : D ^ k * b ^ k = 1 := by
      rw [← (show Commute D b from hdb.trans hbd.symm).mul_pow, hdb, one_pow]
    refine (Function.LeftInverse.injective (g := ⇑(D ^ k))) ?_
    intro x
    rw [← Module.End.mul_apply, hleft]
    rfl
  change (c ^ k • ((b ^ k) ∘ₗ ((a - z • 1) ^ k))).ker = _
  rw [LinearMap.ker_smul _ _ (pow_ne_zero _ hc)]
  exact LinearMap.ker_comp_of_ker_eq_bot _ hker

private lemma scaled_spectralSpace (M : Matrix d d ℂ) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    spectralSpace (c • M) (c * z) = spectralSpace M z := by
  let e : Matrix d d ℂ ≃ₐ[ℂ] Module.End ℂ (d → ℂ) := Matrix.toLinAlgEquiv'
  simp only [spectralSpace, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.genEigenspace_nat]
  change ((e (c • M) - (c * z) • 1) ^ _).ker = ((e M - z • 1) ^ _).ker
  rw [map_smul]
  have he : c • e M - (c * z) • (1 : Module.End ℂ (d → ℂ)) = c • (e M - z • 1) := by
    simp only [smul_sub, smul_smul]
  rw [he, smul_pow, LinearMap.ker_smul _ _ (pow_ne_zero _ hc)]

private lemma conj_space_iff (M : Matrix d d ℂ) (hM : M.map star = M) (z : ℂ) (v : d → ℂ) :
    v ∈ spectralSpace M z ↔ star v ∈ spectralSpace M (star z) := by
  have hh (a : ℂ) (x : d → ℂ) :
      star ((toLin' M - a • 1 : Module.End ℂ (d → ℂ)) x) =
      ((toLin' M - (star a) • 1 : Module.End ℂ (d → ℂ)) (star x)) := by
    change star (M *ᵥ x - a • x) = M *ᵥ star x - star a • star x
    rw [star_sub, star_mulVec_eq, hM, star_smul]
  have hp (a : ℂ) (k : ℕ) (x : d → ℂ) :
      star (((toLin' M - a • 1) ^ k : Module.End ℂ (d → ℂ)) x) =
      (((toLin' M - (star a) • 1) ^ k : Module.End ℂ (d → ℂ)) (star x)) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih => simp only [pow_succ', Module.End.mul_apply, hh, ih]
  have hf (a : ℂ) (x : d → ℂ) (hx : x ∈ spectralSpace M a) : star x ∈ spectralSpace M (star a) := by
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
    apply (Module.End.mem_maxGenEigenspace _ _ _).mpr
    exact ⟨k, (hp a k x).symm.trans (by rw [hk, star_zero])⟩
  exact ⟨hf z v, fun hv => by simpa using hf (star z) (star v) hv⟩

private lemma negative_eq_positive_conj (H M : Matrix d d ℂ)
    (hH : H.map star = -H) (hM : M.map star = M) (z : ℂ) :
    sigNeg ((hermitianQuad H).restrict ((spectralSpace M z).restrictScalars ℝ)) =
    sigPos ((hermitianQuad H).restrict ((spectralSpace M (star z)).restrictScalars ℝ)) := by
  let X := (spectralSpace M z).restrictScalars ℝ
  let Y := (spectralSpace M (star z)).restrictScalars ℝ
  let e : Y ≃ₗ[ℝ] X := {
    toFun v := ⟨star v.val, by
      change star v.val ∈ spectralSpace M z
      simpa using (conj_space_iff M hM (star z) v.val).mp v.property⟩
    invFun v := ⟨star v.val, (conj_space_iff M hM z v.val).mp v.property⟩
    left_inv v := Subtype.ext (star_star v.val)
    right_inv v := Subtype.ext (star_star v.val)
    map_add' v w := Subtype.ext (star_add v.val w.val)
    map_smul' r v := Subtype.ext (by simp [star_smul, star_trivial]) }
  have hq (v : d → ℂ) : hermitianQuad H (star v) = -hermitianQuad H v := by
    have h := pairing_conj_both H v v
    rw [hH] at h
    have hneg : pairing (-H) (star v) (star v) = -pairing H (star v) (star v) := by
      simp [pairing, Matrix.neg_mulVec, dotProduct_neg]
    have he := congrArg Complex.re (hneg.symm.trans h)
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at he
    exact neg_eq_iff_eq_neg.mp he
  have hiso : Equivalent ((hermitianQuad H).restrict Y) (-((hermitianQuad H).restrict X)) :=
    ⟨{ toLinearEquiv := e
       map_app' := fun v => by
         change -hermitianQuad H (star v.val) = hermitianQuad H v.val
         rw [hq, neg_neg] }⟩
  exact hiso.sigPos_eq.symm

end NormalizedCZ

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open NormalizedCZ
open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)

private lemma star_complexify {n : ℕ} (A : GroupedRealMatrix n) : (complexify A).map star = complexify A := by
  ext i j
  simp [complexify]

private lemma complexify_preserves_krein {n : ℕ} {A : GroupedRealMatrix n} (hA : IsSymplectic A) :
    (complexify A)ᴴ * kreinMatrix n * complexify A = kreinMatrix n := by
  simp only [complexify_transpose, kreinMatrix, mul_smul_comm, smul_mul_assoc, ← complexify_mul]
  exact congrArg (fun X => (-Complex.I) • complexify X) hA

private def unitSpectrum {n : ℕ} (A : GroupedRealMatrix n) : Finset ℂ :=
  (eigenvalues A).filter (fun z => ‖z‖ = 1)

private def positiveHalf {n : ℕ} (A : GroupedRealMatrix n) (z : ℂ) : ℕ := kreinPositive A z / 2

private def kreinWeight {n : ℕ} (A : GroupedRealMatrix n) (z : ℂ) : ℤ :=
  (positiveHalf A z : ℤ) - positiveHalf A (star z)

private lemma unitSpectrum_conj {n : ℕ} {A : GroupedRealMatrix n} {z : ℂ} :
    star z ∈ unitSpectrum A ↔ z ∈ unitSpectrum A := by
  have aux (z : ℂ) (hz : z ∈ eigenvalues A) : star z ∈ eigenvalues A := by
    rw [eigenvalues_iff_genSpace, generalizedSpace_eq_spectralSpace] at hz ⊢
    contrapose! hz
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have hmem := (conj_space_iff _ (star_complexify A) z v).mp hv
    rw [hz, Submodule.mem_bot] at hmem
    exact star_eq_zero.mp hmem
  simp only [unitSpectrum, Finset.mem_filter, norm_star, and_congr_left_iff]
  exact fun _ => ⟨fun h => by simpa using aux (star z) h, aux z⟩

private lemma sum_kreinWeight {n : ℕ} (A : GroupedRealMatrix n) :
    ∑ z ∈ unitSpectrum A, kreinWeight A z = 0 := by
  have h : (∑ z ∈ unitSpectrum A, (positiveHalf A (star z) : ℤ)) =
      ∑ z ∈ unitSpectrum A, (positiveHalf A z : ℤ) :=
    Finset.sum_bij' (fun z _ => star z) (fun z _ => star z)
      (fun _ hz => unitSpectrum_conj.mpr hz) (fun _ hz => unitSpectrum_conj.mpr hz)
      (fun _ _ => star_star _) (fun _ _ => star_star _) (fun _ _ => by simp)
  simp only [kreinWeight, Finset.sum_sub_distrib, h, sub_self]

private lemma squaredRotation_unitSpectrum {n : ℕ} (A : GroupedRealMatrix n) :
    spectralRotation A ^ 2 = (∏ z ∈ unitSpectrum A, z ^ positiveHalf A z) ^ 2 := by
  classical
  unfold spectralRotation
  rw [mul_pow, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
  simp only [neg_one_sq, one_pow, one_mul, ← Finset.prod_pow]
  refine Finset.prod_subset (fun z hz => ?_) (fun z hz hnot => ?_)
  · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.1⟩
  · obtain ⟨hz', hn⟩ := Finset.mem_filter.mp hz
    by_cases h1 : z = 1
    · simp [h1]
    by_cases h2 : z = -1
    · rw [h2, ← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
    exact (hnot (Finset.mem_filter.mpr ⟨hz', hn, h1, h2⟩)).elim

private lemma conj_eq_inv_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, mul_comm]

private lemma squaredRotation_eq_prod_weight {n : ℕ} (A : GroupedRealMatrix n) :
    spectralRotation A ^ 2 = ∏ z ∈ unitSpectrum A, z ^ kreinWeight A z := by
  classical
  rw [squaredRotation_unitSpectrum]
  have h : (∏ z ∈ unitSpectrum A, z ^ (-(positiveHalf A (star z) : ℤ))) =
      ∏ z ∈ unitSpectrum A, z ^ positiveHalf A z := by
    refine Finset.prod_bij' (fun z _ => star z) (fun z _ => star z)
      (fun _ hz => unitSpectrum_conj.mpr hz) (fun _ hz => unitSpectrum_conj.mpr hz)
      (fun _ _ => star_star _) (fun _ _ => star_star _) ?_
    intro z hz
    rw [conj_eq_inv_of_norm_one (Finset.mem_filter.mp hz).2]
    simp
  have hprod : (∏ z ∈ unitSpectrum A, z ^ kreinWeight A z) =
      (∏ z ∈ unitSpectrum A, z ^ positiveHalf A z) *
      (∏ z ∈ unitSpectrum A, z ^ (-(positiveHalf A (star z) : ℤ))) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro z hz
    rw [kreinWeight, sub_eq_add_neg, zpow_add₀ (norm_ne_zero_iff.mp (by rw [(Finset.mem_filter.mp hz).2]; norm_num)), zpow_natCast]
  rw [hprod, h, pow_two]

private def shiftedUnitMatrix {n : ℕ} (μ : ℂ) (A : GroupedRealMatrix n) : CMat n :=
  μ⁻¹ • complexify A

private lemma shiftedUnitMatrix_continuous (n : ℕ) (μ : ℂ) :
    Continuous (shiftedUnitMatrix (n := n) μ) :=
  (continuous_const (y := μ⁻¹)).smul (continuous_complexify n)

private lemma shiftedUnitMatrix_preserves {n : ℕ} {μ : ℂ} (hμ : ‖μ‖ = 1)
    {A : GroupedRealMatrix n} (hA : IsSymplectic A) :
    (shiftedUnitMatrix μ A)ᴴ * kreinMatrix n * shiftedUnitMatrix μ A = kreinMatrix n := by
  have hs : star (μ⁻¹) * μ⁻¹ = 1 := by
    rw [star_inv₀, conj_eq_inv_of_norm_one hμ, inv_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hμ]; norm_num))]
  rw [shiftedUnitMatrix, Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, smul_smul, complexify_preserves_krein hA, mul_comm μ⁻¹, hs, one_smul]

private lemma shiftedUnitMatrix_cut {n : ℕ} {A : GroupedRealMatrix n} {μ : ℂ} (hμ : μ ≠ 0)
    (hroot : μ ∉ eigenvalues A) : (shiftedUnitMatrix μ A - 1).det ≠ 0 := by
  have hdet : (complexify A - μ • 1).det ≠ 0 := by
    intro hzero
    apply hroot
    rw [eigenvalues, Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, ← neg_sub, Matrix.det_neg, hzero, mul_zero]
  have heq : shiftedUnitMatrix μ A - 1 = μ⁻¹ • (complexify A - μ • 1) := by
    simp [shiftedUnitMatrix, smul_sub, smul_smul, hμ]
  rw [heq, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hμ)) hdet

private lemma chart_space {n : ℕ} {A : GroupedRealMatrix n} {μ : ℂ} (hμ : μ ≠ 0)
    (hcut : (shiftedUnitMatrix μ A - 1).det ≠ 0) (s : ℝ) :
    spectralSpace (matrixCayley (shiftedUnitMatrix μ A)) (s : ℂ) =
      generalizedSpace A (μ * circleUncayley s) := by
  rw [generalizedSpace_eq_spectralSpace]
  have h := matrixCayley_genSpace _ hcut _ (circleUncayley_ne_one s)
  change spectralSpace _ (circleCayley (circleUncayley s)) = _ at h
  rw [circleCayley_circleUncayley] at h
  simpa only [shiftedUnitMatrix, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul,
    scaled_spectralSpace (complexify A) (inv_ne_zero hμ)] using
      h.trans (show spectralSpace (shiftedUnitMatrix μ A) (circleUncayley s) = _ by
        simpa only [shiftedUnitMatrix, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul] using
          scaled_spectralSpace (complexify A) (inv_ne_zero hμ) (μ * circleUncayley s))

private lemma chart_weight_eq {n : ℕ} {A : GroupedRealMatrix n} {μ : ℂ} (hμ : μ ≠ 0)
    (hcut : (shiftedUnitMatrix μ A - 1).det ≠ 0) (s : ℝ) :
    signedMultiplicity (kreinMatrix n) (matrixCayley (shiftedUnitMatrix μ A)) s =
      2 * kreinWeight A (μ * circleUncayley s) := by
  let z := μ * circleUncayley s
  have heven (w : ℂ) : 2 * (positiveHalf A w : ℤ) = (kreinPositive A w : ℤ) := by
    obtain ⟨k, hk⟩ := kreinPositive_even A w
    exact_mod_cast (show 2 * positiveHalf A w = kreinPositive A w by unfold positiveHalf; omega)
  have hneg : sigNeg ((hermitianQuad (kreinMatrix n)).restrict ((generalizedSpace A z).restrictScalars ℝ)) =
      kreinPositive A (star z) := by
    rw [← sigPos_eq_kreinPositive, generalizedSpace_eq_spectralSpace, generalizedSpace_eq_spectralSpace]
    exact negative_eq_positive_conj _ _ (star_kreinMatrix n) (star_complexify A) z
  unfold signedMultiplicity
  dsimp only
  rw [chart_space hμ hcut, sigPos_eq_kreinPositive]
  change (kreinPositive A z : ℤ) - _ = 2 * kreinWeight A z
  rw [hneg, kreinWeight, mul_sub, heven, heven]

private def chartPhase {n : ℕ} (μ : ℂ) (A : GroupedRealMatrix n) : ℝ :=
  - (integratedIndex (kreinMatrix n) (matrixCayley (shiftedUnitMatrix μ A)) -
    (sigNeg (hermitianQuad (kreinMatrix n)) : ℝ) * Real.pi) / (2 * Real.pi)

private def chartDomain (n : ℕ) (μ : ℂ) : Set (GroupedRealMatrix n) :=
  {A | IsSymplectic A ∧ (shiftedUnitMatrix μ A - 1).det ≠ 0}

private lemma chartPhase_continuousOn (n : ℕ) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    ContinuousOn (chartPhase (n := n) μ) (chartDomain n μ) := by
  have hcont : ContinuousOn (fun A : GroupedRealMatrix n => matrixCayley (shiftedUnitMatrix μ A))
      (chartDomain n μ) := by
    intro A hA
    have hsub : Continuous (fun B : GroupedRealMatrix n => shiftedUnitMatrix μ B - 1) :=
      (shiftedUnitMatrix_continuous n μ).sub continuous_const
    have hAdd : Continuous (fun B : GroupedRealMatrix n => shiftedUnitMatrix μ B + 1) :=
      (shiftedUnitMatrix_continuous n μ).add continuous_const
    exact ((continuousAt_const (y := Complex.I)).smul (hAdd.continuousAt.mul
      ((continuousAt_matrix_inv hA.2).comp (x := A) hsub.continuousAt))).continuousWithinAt
  have hmaps : MapsTo (fun A : GroupedRealMatrix n => matrixCayley (shiftedUnitMatrix μ A))
      (chartDomain n μ) (selfAdjointSet (kreinMatrix n)) :=
    fun A hA => matrixCayley_selfAdjoint (kreinMatrix_conjTranspose n) (shiftedUnitMatrix_preserves hμ hA.1) hA.2
  exact (((continuousOn_integratedIndex (kreinMatrix_conjTranspose n) (kreinMatrix_unit n)).comp hcont hmaps
    |>.sub continuousOn_const).neg).div_const _

private lemma phaseTurn_chart_factor (s : ℝ) (k : ℤ) :
    phaseTurn (-(k : ℝ) * (Real.arctan s + Real.pi / 2) / Real.pi) = (circleUncayley s) ^ k := by
  have har := centeredArg_circleUncayley s
  have hex := exp_centeredArg (circleUncayley_unit s)
  unfold phaseTurn
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_intCast]
  rw [show 2 * (Real.pi : ℂ) * Complex.I *
    (-(k : ℂ) * ((Real.arctan s : ℂ) + (Real.pi / ((2 : ℝ) : ℂ))) / (Real.pi : ℂ)) =
      (k : ℂ) * (Complex.I * (centeredArg (circleUncayley s) : ℂ) - Real.pi * Complex.I) by
    rw [har]; push_cast; field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]; ring]
  rw [Complex.exp_int_mul, Complex.exp_sub, hex, Complex.exp_pi_mul_I, div_neg, div_one, neg_neg]

private lemma chartPhase_eq {n : ℕ} {A : GroupedRealMatrix n} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (hspace : A ∈ chartDomain n μ) :
    spectralRotation A ^ 2 = phaseTurn (chartPhase μ A) := by
  classical
  let T := matrixCayley (shiftedUnitMatrix μ A)
  have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ]; norm_num)
  have hcut := hspace.2
  have hμspec : μ ∉ eigenvalues A := by
    rw [eigenvalues_iff_genSpace, not_ne_iff, generalizedSpace_eq_spectralSpace]
    have h := scaled_spectralSpace (complexify A) (inv_ne_zero hμ0) μ
    rw [inv_mul_cancel₀ hμ0] at h
    rw [← h, spectralSpace, Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat]
    rw [one_smul]
    let e : CMat n ≃ₐ[ℂ] Module.End ℂ (Coord n → ℂ) := Matrix.toLinAlgEquiv'
    change ((e (shiftedUnitMatrix μ A) - 1) ^ _).ker = ⊥
    rw [← map_one e, ← map_sub, LinearMap.ker_eq_bot]
    change Function.Injective (fun v => (e (shiftedUnitMatrix μ A - 1) ^ _) v)
    simp only [Module.End.pow_apply]
    exact ((Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hcut))).iterate _)
  have hmem (s : ℝ) : s ∈ realRoots T ↔ μ * circleUncayley s ∈ unitSpectrum A := by
    rw [realRoots_iff_genSpace, chart_space hμ0 hcut, ← eigenvalues_iff_genSpace]
    simp [unitSpectrum, hμ, circleUncayley_unit]
  have hright (z : ℂ) (hz : z ∈ unitSpectrum A) :
      μ * circleUncayley (circleCayley (μ⁻¹ * z)).re = z := by
    obtain ⟨hr, hn⟩ := Finset.mem_filter.mp hz
    have hne : μ⁻¹ * z ≠ 1 := by
      intro h
      apply hμspec
      rwa [show μ = z by calc
        μ = μ * (μ⁻¹ * z) := by rw [h, mul_one]
        _ = z := by rw [← mul_assoc, mul_inv_cancel₀ hμ0, one_mul]]
    rw [circleUncayley_circleCayley (by simp [hμ, hn]) hne,
      ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul]
  have hleft (s : ℝ) : (circleCayley (μ⁻¹ * (μ * circleUncayley s))).re = s := by
    rw [← mul_assoc, inv_mul_cancel₀ hμ0, one_mul, circleCayley_circleUncayley, Complex.ofReal_re]
  have bijProd (f : ℂ → ℂ) : (∏ s ∈ realRoots T, f (μ * circleUncayley s)) = ∏ z ∈ unitSpectrum A, f z :=
    Finset.prod_bij' (fun s _ => μ * circleUncayley s) (fun z _ => (circleCayley (μ⁻¹ * z)).re)
      (fun _ hs => (hmem _).mp hs) (fun z hz => (hmem _).mpr (by rwa [hright z hz]))
      (fun _ _ => hleft _) (fun _ hz => hright _ hz) (fun _ _ => rfl)
  have hsum : (∑ s ∈ realRoots T, kreinWeight A (μ * circleUncayley s)) = 0 := by
    rw [← sum_kreinWeight A]
    exact Finset.sum_bij' (fun s _ => μ * circleUncayley s) (fun z _ => (circleCayley (μ⁻¹ * z)).re)
      (fun _ hs => (hmem _).mp hs) (fun z hz => (hmem _).mpr (by rwa [hright z hz]))
      (fun _ _ => hleft _) (fun _ hz => hright _ hz) (fun _ _ => rfl)
  have hformula : chartPhase μ A = ∑ s ∈ realRoots T,
      -(kreinWeight A (μ * circleUncayley s) : ℝ) * (Real.arctan s + Real.pi / 2) / Real.pi := by
    change -(integratedIndex (kreinMatrix n) T - _) / _ = _
    rw [integratedIndex_eq (kreinMatrix_conjTranspose n) (kreinMatrix_unit n)
      (matrixCayley_selfAdjoint (kreinMatrix_conjTranspose n) (shiftedUnitMatrix_preserves hμ hspace.1) hcut),
      add_sub_cancel_left, ← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    rw [chart_weight_eq hμ0 hcut]
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [hformula, turn_sum, squaredRotation_eq_prod_weight, ← bijProd]
  simp only [phaseTurn_chart_factor, mul_zpow, Finset.prod_mul_distrib]
  have hμprod : ∀ U : Finset ℝ, (∏ s ∈ U, μ ^ kreinWeight A (μ * circleUncayley s)) =
      μ ^ (∑ s ∈ U, kreinWeight A (μ * circleUncayley s)) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hμ0, ih]
  rw [hμprod, hsum, zpow_zero, one_mul]

private lemma squaredRotation_continuousOn (n : ℕ) :
    ContinuousOn (fun A : GroupedRealMatrix n => spectralRotation A ^ 2) {A | IsSymplectic A} := by
  classical
  intro A hA
  let S : Set ℂ := {z | ‖z‖ = 1}
  have hinf : S.Infinite := by
    have h : Set.InjOn circleUncayley Set.univ := by
      intro x _ y _ hxy
      have := congrArg (fun z => (circleCayley z).re) hxy
      simpa only [circleCayley_circleUncayley, Complex.ofReal_re] using this
    exact ((Set.infinite_univ.image h).mono (by rintro _ ⟨s, -, rfl⟩; exact circleUncayley_unit s))
  obtain ⟨μ, hμ, hμspec⟩ := hinf.exists_notMem_finset (eigenvalues A)
  have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp (by change ‖μ‖ = 1 at hμ; rw [hμ]; norm_num)
  have hcut := shiftedUnitMatrix_cut hμ0 hμspec
  have hlocal : chartDomain n μ ∈ 𝓝[{A | IsSymplectic A}] A := by
    have hc : Continuous (fun B : GroupedRealMatrix n => (shiftedUnitMatrix μ B - 1).det) :=
      ((shiftedUnitMatrix_continuous n μ).sub continuous_const).matrix_det
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually_ne hcut))
  have hc : Continuous phaseTurn := by unfold phaseTurn; fun_prop
  have h := hc.continuousAt.comp_continuousWithinAt (chartPhase_continuousOn n hμ A ⟨hA, hcut⟩)
  exact (h.congr (fun B hB => chartPhase_eq hμ hB) (chartPhase_eq hμ ⟨hA, hcut⟩)).mono_of_mem_nhdsWithin hlocal

end QAlgorithms.Papers.Independent.Gap50repair.P01

open Set Matrix QuadraticMap QuadraticForm
open scoped Matrix.Norms.Frobenius ComplexConjugate BigOperators

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open NormalizedCZ
open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)

private def splitComplex {n : ℕ} (v : Coord n → ℂ) : (Fin n → ℂ) × (Fin n → ℂ) :=
  (fun i => v (Sum.inl i) + Complex.I * v (Sum.inr i),
    fun i => v (Sum.inl i) - Complex.I * v (Sum.inr i))

private def splitComplexEquiv (n : ℕ) : (Coord n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) × (Fin n → ℂ) where
  toFun := splitComplex
  invFun w := Sum.elim (fun i => (w.1 i + w.2 i) / 2) (fun i => (w.1 i - w.2 i) / (2 * Complex.I))
  left_inv v := by
    funext i
    cases i with
    | inl i => simp [splitComplex]
    | inr i => simp [splitComplex]; field_simp [Complex.I_ne_zero]; ring
  right_inv w := by
    apply Prod.ext <;> funext i <;> simp [splitComplex] <;> field_simp [Complex.I_ne_zero] <;> ring
  map_add' v w := by apply Prod.ext <;> funext i <;> simp [splitComplex, mul_add] <;> abel
  map_smul' z v := by apply Prod.ext <;> funext i <;> simp [splitComplex, smul_eq_mul] <;> ring

private lemma action_blocks {n : ℕ} {A : GroupedRealMatrix n}
    (hA : CommutesWithComplexStructure A) :
    A = fromBlocks A.toBlocks₁₁ (-A.toBlocks₂₁) A.toBlocks₂₁ A.toBlocks₁₁ := by
  have h := (complex_linearity_blocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂).1.mp
    (by simpa only [Matrix.fromBlocks_toBlocks] using hA)
  nth_rw 1 [← Matrix.fromBlocks_toBlocks A]
  rw [h.1, h.2, neg_neg]

private lemma complexify_split {n : ℕ} (A : GroupedRealMatrix n)
    (hA : CommutesWithComplexStructure A) (v : Coord n → ℂ) :
    splitComplexEquiv n (complexify A *ᵥ v) =
      ((complexActionMatrix A) *ᵥ (splitComplexEquiv n v).1,
        ((complexActionMatrix A).map star) *ᵥ (splitComplexEquiv n v).2) := by
  generalize hF : A.toBlocks₁₁ = F
  generalize hG : A.toBlocks₂₁ = G
  have hB := action_blocks hA
  rw [hF, hG] at hB
  rw [hB]
  have hI := Complex.I_mul_I
  apply Prod.ext <;> funext i <;>
    simp only [splitComplexEquiv, splitComplex, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, complexActionMatrix, Matrix.map_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      complexify, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
      Complex.ofReal_neg, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  all_goals
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    first
    | linear_combination (-(G i j : ℂ) * v (Sum.inl j) + (F i j : ℂ) * v (Sum.inr j)) * hI
    | linear_combination (-(G i j : ℂ) * v (Sum.inr j)) * hI

private lemma split_hermitianQuad {n : ℕ} (v : Coord n → ℂ) :
    hermitianQuad (kreinMatrix n) v =
      ((∑ i, Complex.normSq ((splitComplexEquiv n v).1 i)) -
        (∑ i, Complex.normSq ((splitComplexEquiv n v).2 i))) / 2 := by
  change (star v ⬝ᵥ kreinMatrix n *ᵥ v).re = _
  rw [← kreinPairing_eq_re, kreinPairing, omegaC, Complex.im_sum, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [splitComplexEquiv, splitComplex, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.normSq_apply, Complex.sub_im, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.I_mul_re, Complex.I_re, Complex.I_im]
  ring

private lemma split_genSpace {n : ℕ} (A : GroupedRealMatrix n) (hA : CommutesWithComplexStructure A)
    (z : ℂ) (v : Coord n → ℂ) :
    v ∈ generalizedSpace A z ↔
      (splitComplexEquiv n v).1 ∈ spectralSpace (complexActionMatrix A) z ∧
      (splitComplexEquiv n v).2 ∈ spectralSpace ((complexActionMatrix A).map star) z := by
  let E := splitComplexEquiv n
  let S := (toLin' (complexify A) - z • 1 : Module.End ℂ (Coord n → ℂ))
  let P := (toLin' (complexActionMatrix A) - z • 1 : Module.End ℂ (Fin n → ℂ))
  let Q := (toLin' ((complexActionMatrix A).map star) - z • 1 : Module.End ℂ (Fin n → ℂ))
  have hS (v : Coord n → ℂ) : E (S v) = (P (E v).1, Q (E v).2) := by
    change E (complexify A *ᵥ v - z • v) =
      (complexActionMatrix A *ᵥ (E v).1 - z • (E v).1,
        (complexActionMatrix A).map star *ᵥ (E v).2 - z • (E v).2)
    rw [map_sub, map_smul, complexify_split A hA v]
    rfl
  have hp (k : ℕ) (v : Coord n → ℂ) : E ((S ^ k) v) = ((P ^ k) (E v).1, (Q ^ k) (E v).2) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih => simp only [pow_succ, Module.End.mul_apply, ih, hS]
  rw [generalizedSpace_eq_spectralSpace]
  simp only [spectralSpace, Module.End.mem_maxGenEigenspace]
  change (∃ k : ℕ, (S ^ k) v = 0) ↔
    (∃ k : ℕ, (P ^ k) (E v).1 = 0) ∧ (∃ k : ℕ, (Q ^ k) (E v).2 = 0)
  constructor
  · rintro ⟨k, hk⟩
    have heq := hp k v
    rw [hk, map_zero] at heq
    exact ⟨⟨k, (congrArg Prod.fst heq).symm⟩, ⟨k, (congrArg Prod.snd heq).symm⟩⟩
  · rintro ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    refine ⟨j + k, E.injective ?_⟩
    rw [hp, map_zero]
    apply Prod.ext
    · simp [add_comm j k, pow_add, Module.End.mul_apply, hj]
    · simp [pow_add, Module.End.mul_apply, hk]

set_option maxHeartbeats 1000000 in
private lemma positiveHalf_eq_finrank {n : ℕ} (A : GroupedRealMatrix n)
    (hA : CommutesWithComplexStructure A) (z : ℂ) :
    positiveHalf A z = Module.finrank ℂ (spectralSpace (complexActionMatrix A) z) := by
  let W := (generalizedSpace A z).restrictScalars ℝ
  let U := (spectralSpace (complexActionMatrix A) z).restrictScalars ℝ
  let Q := (hermitianQuad (kreinMatrix n)).restrict W
  let E := (splitComplexEquiv n).restrictScalars ℝ
  let P : W →ₗ[ℝ] U := ((LinearMap.fst ℝ _ _).comp (E.toLinearMap.comp W.subtype)).codRestrict U
    (fun v => ((split_genSpace A hA z v.val).mp v.property).1)
  let S : U →ₗ[ℝ] W := (E.symm.toLinearMap.comp ((LinearMap.inl ℝ _ _).comp U.subtype)).codRestrict W
    (fun u => (split_genSpace A hA z _).mpr (by
      change (E (E.symm (u.val, 0))).1 ∈ spectralSpace (complexActionMatrix A) z ∧
        (E (E.symm (u.val, 0))).2 ∈ spectralSpace ((complexActionMatrix A).map star) z
      rw [LinearEquiv.apply_symm_apply]
      exact ⟨u.property, Submodule.zero_mem _⟩))
  have hS (u : U) : E (S u).val = (u.val, 0) := E.apply_symm_apply _
  have hP (v : W) : (P v).val = (E v.val).1 := rfl
  have hf (w : Fin n → ℂ) : 0 ≤ ∑ i, Complex.normSq (w i) := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  have hfp (w : Fin n → ℂ) (hw : w ≠ 0) : 0 < ∑ i, Complex.normSq (w i) := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by simpa [funext_iff] using hw
    exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  have hsig : sigPos Q = Module.finrank ℝ U := by
    apply le_antisymm
    · obtain ⟨V, hV, hp⟩ := exists_finrank_eq_sigPos_and_posDef Q
      rw [← hV]
      let T : V →ₗ[ℝ] U := P.comp V.subtype
      have hzero (v : V) (hv : T v = 0) : v = 0 := by
        by_contra hne
        have hpv : 0 < Q v.val := hp v hne
        change P v.val = 0 at hv
        have hv0 : (E v.val.val).1 = 0 := by rw [← hP, hv]; rfl
        change 0 < hermitianQuad (kreinMatrix n) v.val.val at hpv
        rw [split_hermitianQuad] at hpv
        change 0 < ((∑ i, Complex.normSq ((E v.val.val).1 i)) - ∑ i, Complex.normSq ((E v.val.val).2 i)) / 2 at hpv
        rw [hv0] at hpv
        have hw := hf (E v.val.val).2
        simp only [Pi.zero_apply, Complex.normSq_zero, Finset.sum_const_zero, zero_sub] at hpv
        linarith
      apply LinearMap.finrank_le_finrank_of_injective (f := T)
      intro x y hxy
      change T x = T y at hxy
      have hxy0 : T (x - y) = 0 := (T.map_sub x y).trans (sub_eq_zero.mpr hxy)
      exact sub_eq_zero.mp (hzero (x - y) hxy0)
    · have hinj : Function.Injective S := by
        intro u v huv
        apply Subtype.ext
        simpa only [hS] using congrArg (fun w : W => (E w.val).1) huv
      rw [← LinearMap.finrank_range_of_inj hinj]
      apply le_sigPos_of_posDef
      rintro ⟨_, u, rfl⟩ hne
      have hu : u.val ≠ 0 := by
        intro hu
        have : u = 0 := Subtype.ext hu
        subst u
        exact hne (by simp)
      change 0 < hermitianQuad (kreinMatrix n) (S u).val
      rw [split_hermitianQuad]
      change 0 < ((∑ i, Complex.normSq ((E (S u).val).1 i)) - ∑ i, Complex.normSq ((E (S u).val).2 i)) / 2
      rw [hS]
      simpa using hfp u.val hu
  have hdim : Module.finrank ℝ U = 2 * Module.finrank ℂ (spectralSpace (complexActionMatrix A) z) := by
    let Y := spectralSpace (complexActionMatrix A) z
    change Module.finrank ℝ Y = 2 * Module.finrank ℂ Y
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
  rw [sigPos_eq_kreinPositive] at hsig
  simp only [positiveHalf, hsig, hdim]
  omega

private lemma positiveHalf_eq_rootMultiplicity {n : ℕ} (A : GroupedRealMatrix n)
    (hA : CommutesWithComplexStructure A) (z : ℂ) :
    positiveHalf A z = (complexActionMatrix A).charpoly.rootMultiplicity z := by
  rw [positiveHalf_eq_finrank A hA, spectralSpace, LinearMap.finrank_maxGenEigenspace_eq,
    Matrix.charpoly_toLin']

private lemma action_roots_unit {n : ℕ} (A : GroupedRealMatrix n) (hA : IsUnitaryReal A)
    {z : ℂ} (hz : z ∈ (complexActionMatrix A).charpoly.roots) : ‖z‖ = 1 := by
  let M := complexActionMatrix A
  have hm : Module.End.HasEigenvalue (Matrix.toLin' M) z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz
  obtain ⟨v, hv⟩ := hm.exists_hasEigenvector
  have hv0 := hv.2
  have he : M *ᵥ v = z • v := by
    exact (Module.End.mem_eigenspace_iff.mp hv.1)
  have hd := calc
    star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
      rw [Matrix.star_mulVec M v, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
    _ = star v ⬝ᵥ v := by rw [hA.2, Matrix.one_mulVec]
  rw [he, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hd
  have hnon : star v ⬝ᵥ v ≠ 0 := by
    rw [dotProduct_comm]
    have hpos : 0 < ∑ j, Complex.normSq (v j) := by
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by simpa [funext_iff] using hv0
      exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (v j))
        ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
    simpa only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_sum,
      Complex.ofReal_ne_zero] using (show (↑(∑ j, Complex.normSq (v j)) : ℂ) ≠ 0 from by exact_mod_cast hpos.ne')
  have hz1 := mul_right_cancel₀ hnon (hd.trans (one_mul _).symm)
  have hn := congrArg norm hz1
  rw [norm_mul, norm_star, norm_one] at hn
  nlinarith [norm_nonneg z]

private lemma action_roots_subset {n : ℕ} (A : GroupedRealMatrix n) (hA : IsUnitaryReal A) :
    (complexActionMatrix A).charpoly.roots.toFinset ⊆ unitSpectrum A := by
  intro z hz
  apply Finset.mem_filter.mpr
  refine ⟨?_, action_roots_unit A hA (Multiset.mem_toFinset.mp hz)⟩
  apply (eigenvalues_iff_genSpace A z).mpr
  intro hbot
  have hpos : 0 < (complexActionMatrix A).charpoly.rootMultiplicity z := by
    rw [← Polynomial.count_roots, Multiset.count_pos]
    exact Multiset.mem_toFinset.mp hz
  rw [← positiveHalf_eq_rootMultiplicity A hA.1, positiveHalf, ← sigPos_eq_kreinPositive, hbot] at hpos
  have hzero := _root_.sigPos_le_finrank ((hermitianQuad (kreinMatrix n)).restrict
    ((⊥ : Submodule ℂ (Coord n → ℂ)).restrictScalars ℝ))
  rw [Submodule.restrictScalars_bot, finrank_bot] at hzero
  rw [Submodule.restrictScalars_bot] at hpos
  omega

private lemma squaredRotation_eq_det_of_unitary {n : ℕ} (A : GroupedRealMatrix n) (hA : IsUnitaryReal A) :
    spectralRotation A ^ 2 = complexActionDet A ^ 2 := by
  classical
  rw [squaredRotation_unitSpectrum, complexActionDet, Matrix.det_eq_prod_roots_charpoly]
  congr 1
  simp_rw [positiveHalf_eq_rootMultiplicity A hA.1, ← Polynomial.count_roots]
  exact (Finset.prod_multiset_count_of_subset _ _ (action_roots_subset A hA)).symm

end QAlgorithms.Papers.Independent.Gap50repair.P01

open Matrix Set
open scoped Matrix.Norms.Frobenius Topology ComplexConjugate

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)

private lemma squaredRotation_norm {n : ℕ} (A : GroupedRealMatrix n) : ‖spectralRotation A ^ 2‖ = 1 := by
  classical
  rw [squaredRotation_unitSpectrum, norm_pow, norm_prod]
  have h : (∏ z ∈ unitSpectrum A, ‖z ^ positiveHalf A z‖) = 1 := by
    apply Finset.prod_eq_one
    intro z hz
    rw [norm_pow, (Finset.mem_filter.mp hz).2, one_pow]
  rw [h, one_pow]

private lemma normalizedDet_norm {n : ℕ} (A : GroupedRealMatrix n) (hA : IsSymplectic A) :
    ‖normalizedDet A‖ = 1 := by
  rw [normalizedDet, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.mpr (part_invertible A hA).2)]

private lemma normalizedDet_continuousOn (n : ℕ) :
    ContinuousOn (normalizedDet (n := n)) {A | IsSymplectic A} := by
  have hp : Continuous (complexLinearPart (n := n)) := by unfold complexLinearPart; fun_prop
  have ha : Continuous (complexActionMatrix (n := n)) := by
    unfold complexActionMatrix
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have ht (i j : Coord n) : Continuous (fun A : GroupedRealMatrix n => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact (Complex.continuous_ofReal.comp (ht _ _)).add
      ((continuous_const (y := Complex.I)).mul (Complex.continuous_ofReal.comp (ht _ _)))
  have hd := (ha.comp hp).matrix_det
  intro A hA
  apply ContinuousAt.continuousWithinAt
  exact hd.continuousAt.div (Complex.continuous_ofReal.continuousAt.comp hd.norm.continuousAt)
    (by exact_mod_cast norm_ne_zero_iff.mpr (part_invertible A hA).2)

private lemma normalizedDet_eq_det_of_unitary {n : ℕ} (A : GroupedRealMatrix n) (hA : IsUnitaryReal A) :
    normalizedDet A = complexActionDet A := by
  have hpart : complexLinearPart A = A := by
    unfold complexLinearPart
    have hcomm : A * jMatrix n = jMatrix n * A := hA.1
    rw [← hcomm, mul_assoc, j_sq, mul_neg, mul_one, sub_neg_eq_add, ← two_smul ℝ A,
      smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have hdet := congrArg Matrix.det hA.2
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
  have hn := congrArg norm hdet
  rw [norm_mul, norm_star, norm_one] at hn
  have hnorm : ‖complexActionDet A‖ = 1 := by
    change ‖(complexActionMatrix A).det‖ = 1
    nlinarith [norm_nonneg (complexActionMatrix A).det]
  rw [normalizedDet, hpart, hnorm, Complex.ofReal_one, div_one]

private lemma squaredRotation_of_real_diagonal {n : ℕ} (d : Coord n → ℝ) :
    spectralRotation (diagonal d) ^ 2 = 1 := by
  rw [spectralRotation_sq_eq_turn_phase, spectralPhase_diagonal, phaseTurn]
  simp

private def groupedDiagonal {n : ℕ} (x y : Fin n → ℝ) : GroupedRealMatrix n :=
  Matrix.fromBlocks (Matrix.diagonal x) 0 0 (Matrix.diagonal y)

private lemma groupedDiagonal_as_diagonal {n : ℕ} (x y : Fin n → ℝ) :
    groupedDiagonal x y = Matrix.diagonal (Sum.elim x y) := Matrix.fromBlocks_diagonal _ _

private lemma groupedDiagonal_action_part {n : ℕ} (x y : Fin n → ℝ) :
    complexActionMatrix (complexLinearPart (groupedDiagonal x y)) =
      Matrix.diagonal (fun i => (((x i + y i) / 2 : ℝ) : ℂ)) := by
  unfold complexLinearPart groupedDiagonal
  rw [j_eq_canonicalJ]
  simp only [QAlgorithms.Papers.Independent.Frontier30.P02.canonicalJ, Matrix.fromBlocks_multiply,
    zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one, neg_mul, mul_neg]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [complexActionMatrix, div_eq_mul_inv, add_comm]
    ring
  · have hne : (Sum.inl i : Coord n) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
    simp [complexActionMatrix, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hne]

private lemma normalizedDet_sq_of_groupedDiagonal {n : ℕ} (x y : Fin n → ℝ)
    (hA : IsSymplectic (groupedDiagonal x y)) : normalizedDet (groupedDiagonal x y) ^ 2 = 1 := by
  let r := ∏ i, (x i + y i) / 2
  have hdet : complexActionDet (complexLinearPart (groupedDiagonal x y)) = (r : ℂ) := by
    rw [complexActionDet, groupedDiagonal_action_part, Matrix.det_diagonal, Complex.ofReal_prod]
  have hr : r ≠ 0 := by
    have h := (part_invertible _ hA).2
    rw [hdet] at h
    exact_mod_cast h
  rw [normalizedDet, hdet, Complex.norm_real, Real.norm_eq_abs, div_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, sq_abs, div_self]
  exact_mod_cast pow_ne_zero 2 hr

private def signedScale {n : ℕ} (d a : Fin n → ℝ) : GroupedRealMatrix n :=
  groupedDiagonal (fun i => d i * Real.exp (a i)) (fun i => d i * Real.exp (-a i))

private def signUnitary {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i * d i = 1) : UnitarySpace n :=
  ⟨groupedDiagonal d d, by
    constructor
    · unfold CommutesWithComplexStructure groupedDiagonal
      rw [j_eq_canonicalJ]
      simp only [QAlgorithms.Papers.Independent.Frontier30.P02.canonicalJ, Matrix.fromBlocks_multiply,
        zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg, neg_zero]
    · have ha : complexActionMatrix (groupedDiagonal d d) = diagonal (fun i => (d i : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst j; simp [complexActionMatrix, groupedDiagonal]
        · simp [complexActionMatrix, groupedDiagonal, diagonal_apply_ne _ hij]
      rw [ha, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      change star (d i : ℂ) * (d i : ℂ) = 1
      rw [Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast hd i⟩

private def scaleLie {n : ℕ} (a : Fin n → ℝ) : SymmetricLieSpace n :=
  ⟨groupedDiagonal (fun i => 2 * a i) (fun i => -(2 * a i)), by
    constructor
    · rw [groupedDiagonal_as_diagonal, Matrix.diagonal_transpose]
    · unfold groupedDiagonal omegaMatrix
      simp only [Matrix.fromBlocks_transpose, Matrix.diagonal_transpose, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add,
        one_mul, mul_one, neg_mul, mul_neg, neg_neg, Matrix.diagonal_neg]
      rw [← Matrix.diagonal_neg]
      ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij]⟩

private lemma signedScale_eq_factors {n : ℕ} (d a : Fin n → ℝ) (hd : ∀ i, d i * d i = 1) :
    signedScale d a = (signUnitary d hd).val * NormedSpace.exp ((1 / 2 : ℝ) • (scaleLie a).val) := by
  have hhalf : (1 / 2 : ℝ) • (scaleLie a).val = diagonal (Sum.elim a (fun i => -a i)) := by
    change (1 / 2 : ℝ) • groupedDiagonal (fun i => 2 * a i) (fun i => -(2 * a i)) = _
    rw [groupedDiagonal_as_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext i
    cases i <;> simp [smul_eq_mul]
  rw [hhalf, Matrix.exp_diagonal]
  change signedScale d a = groupedDiagonal d d * diagonal (NormedSpace.exp (Sum.elim a (fun i => -a i)))
  rw [groupedDiagonal_as_diagonal, Matrix.diagonal_mul_diagonal, signedScale, groupedDiagonal_as_diagonal]
  congr 1
  funext i
  cases i <;> simp [Real.exp_eq_exp_ℝ]

private def polarDeform {n : ℕ} (h : SymplecticSpace n ≃ₜ (UnitarySpace n × SymmetricLieSpace n))
    (x : unitInterval × SymplecticSpace n) : SymplecticSpace n :=
  h.symm ((h x.2).1, ⟨(1 - (x.1 : ℝ)) • (h x.2).2.val, by
    obtain ⟨ht, he⟩ := (h x.2).2.property
    constructor
    · rw [Matrix.transpose_smul, ht]
    · rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm,
        ← smul_add, he, smul_zero]⟩)

private lemma polarDeform_continuous {n : ℕ} (h : SymplecticSpace n ≃ₜ (UnitarySpace n × SymmetricLieSpace n)) :
    Continuous (polarDeform h) := by
  apply h.symm.continuous.comp
  apply Continuous.prodMk (h.continuous.comp continuous_snd).fst
  apply Continuous.subtype_mk
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp (h.continuous.comp continuous_snd).snd)

private lemma polarDeform_zero {n : ℕ} (h : SymplecticSpace n ≃ₜ (UnitarySpace n × SymmetricLieSpace n))
    (A : SymplecticSpace n) : polarDeform h (0, A) = A := by
  unfold polarDeform
  convert h.symm_apply_apply A using 2
  exact Prod.ext rfl (Subtype.ext (by simp))

private lemma polarDeform_one {n : ℕ} (h : SymplecticSpace n ≃ₜ (UnitarySpace n × SymmetricLieSpace n))
    (hh : ∀ A : SymplecticSpace n, A.val = (h A).1.val * NormedSpace.exp ((1 / 2 : ℝ) • (h A).2.val))
    (A : SymplecticSpace n) : (polarDeform h (1, A)).val = (h A).1.val := by
  rw [hh (polarDeform h (1, A))]
  simp [polarDeform, NormedSpace.exp_zero]

private lemma polarDeform_signedScale {n : ℕ} (h : SymplecticSpace n ≃ₜ (UnitarySpace n × SymmetricLieSpace n))
    (hh : ∀ A : SymplecticSpace n, A.val = (h A).1.val * NormedSpace.exp ((1 / 2 : ℝ) • (h A).2.val))
    {A : SymplecticSpace n} (d a : Fin n → ℝ) (hd : ∀ i, d i * d i = 1)
    (hA : A.val = signedScale d a) (s : unitInterval) :
    (polarDeform h (s, A)).val = signedScale d ((1 - (s : ℝ)) • a) := by
  have hcoord : h A = (signUnitary d hd, scaleLie a) := by
    apply h.symm.injective
    apply Subtype.ext
    rw [h.symm_apply_apply, hA, hh (h.symm _), h.apply_symm_apply, signedScale_eq_factors d a hd]
  rw [hh (polarDeform h (s, A))]
  simp only [polarDeform, h.apply_symm_apply, hcoord]
  rw [signedScale_eq_factors d _ hd]
  have heq : (1 - (s : ℝ)) • (scaleLie a).val = (scaleLie ((1 - (s : ℝ)) • a)).val := by
    change (1 - (s : ℝ)) • groupedDiagonal _ _ = groupedDiagonal _ _
    simp only [groupedDiagonal_as_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext i
    cases i <;> simp [smul_eq_mul] <;> ring
  rw [heq]

private lemma endpoint_signedScale {n : ℕ} {A : GroupedRealMatrix n}
    (hA : A = 1 ∨ A = wPlus n ∨ A = wMinus n) :
    ∃ d a : Fin n → ℝ, (∀ i, d i * d i = 1) ∧ A = signedScale d a := by
  rcases hA with rfl | rfl | rfl
  · refine ⟨fun _ => 1, 0, by simp, ?_⟩
    simp [signedScale, groupedDiagonal, Matrix.diagonal_one, Matrix.fromBlocks_one]
  · refine ⟨fun _ => -1, 0, by simp, ?_⟩
    simp [signedScale, wPlus, groupedDiagonal, ← Matrix.diagonal_one, Matrix.diagonal_neg,
      Matrix.fromBlocks_diagonal]
  · refine ⟨fun i => if i.val = 0 then 1 else -1, fun i => if i.val = 0 then Real.log 2 else 0,
      fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [signedScale, groupedDiagonal_as_diagonal, wMinus]
    congr 1
    funext i
    cases i with
    | inl i => by_cases hi : i.val = 0 <;> simp [hi, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    | inr i => by_cases hi : i.val = 0 <;> simp [hi, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

end QAlgorithms.Papers.Independent.Gap50repair.P01

namespace QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)

private abbrev WindingInterval := Set.Icc (0 : ℝ) 2

private def windingStart : WindingInterval := ⟨0, by norm_num⟩
private def windingEnd : WindingInterval := ⟨2, by norm_num⟩

private lemma winding_homotopy {F : unitInterval × WindingInterval → ℂ}
    (hF : Continuous F) (hNorm : ∀ x, ‖F x‖ = 1)
    (hStart : ∀ s, F (s, windingStart) = 1) (hEnd : ∀ s, F (s, windingEnd) = 1)
    {f g : ℝ → ℂ}
    (hf : ∀ t : WindingInterval, F (0, t) = f t.val)
    (hg : ∀ t : WindingInterval, F (1, t) = g t.val) : winding f 2 = winding g 2 := by
  let F' : C(unitInterval × WindingInterval, Circle) :=
    ⟨fun x => ⟨F x, mem_sphere_zero_iff_norm.mpr (hNorm x)⟩, hF.subtype_mk _⟩
  let : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  let : ContractibleSpace WindingInterval := (convex_Icc (0 : ℝ) 2).contractibleSpace ⟨0, by norm_num⟩
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace WindingInterval := (convex_Icc (0 : ℝ) 2).locallyPathConnectedSpace
  have hb : Circle.exp 0 = F' (0, windingStart) := by
    apply Circle.ext
    change ((Circle.exp 0 : Circle) : ℂ) = F (0, windingStart)
    rw [Circle.exp_zero, Circle.coe_one, hStart]
  obtain ⟨L, ⟨hL0, hFL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F' _ 0 hb
  have heq (x : unitInterval × WindingInterval) : (Circle.exp (L x) : ℂ) = F x := by
    exact congrArg (fun v : Circle => (v : ℂ)) (congrFun hFL x)
  have hbound (t : WindingInterval) (ht : ∀ s, F (s, t) = 1) (s : unitInterval) :
      L (s, t) = L (0, t) := by
    have hc : Continuous (fun s : unitInterval => L (s, t)) := L.continuous.comp (continuous_id.prodMk continuous_const)
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq hc (continuous_const (y := L (0, t)))
      (by funext r; apply Circle.ext; exact (heq (r, t)).trans ((ht r).trans (ht 0).symm) |>.trans (heq (0, t)).symm)
      0 rfl
    exact congrFun h s
  have hstart (s : unitInterval) : L (s, windingStart) = 0 := (hbound _ hStart s).trans hL0
  have hturn (x : unitInterval × WindingInterval) : F x = turn (L x / (2 * Real.pi)) := by
    rw [← heq x, Circle.coe_exp, turn]
    congr 1
    push_cast
    field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
  have hT : turn (L (0, windingEnd) / (2 * Real.pi)) = turn 0 := by
    rw [← hturn, hEnd 0, turn]
    simp
  obtain ⟨k, hk⟩ := integral_sub_of_turn_eq hT
  rw [sub_zero] at hk
  have lift (s : unitInterval) (q : ℝ → ℂ) (hq : ∀ t : WindingInterval, F (s, t) = q t.val) :
      IsWindingLift q 2 k := by
    let θ : C(WindingInterval, ℝ) :=
      ⟨fun t => L (s, t) / (2 * Real.pi), (L.continuous.comp (continuous_const.prodMk continuous_id)).div_const _⟩
    let θ' := θ.IccExtend (by norm_num : (0 : ℝ) ≤ 2)
    have hθ (t : WindingInterval) : θ' t.val = L (s, t) / (2 * Real.pi) :=
      Set.IccExtend_val (by norm_num : (0 : ℝ) ≤ 2) (⇑θ) t
    refine ⟨θ', θ'.continuous.continuousOn, ?_, ?_, ?_⟩
    · change θ' windingStart.val = _
      rw [hθ, hstart, zero_div]
    · change θ' windingEnd.val = _
      rw [hθ, hbound _ hEnd, hk]
    · intro t ht
      change q (⟨t, ht⟩ : WindingInterval).val = turn (θ' t)
      rw [← hq ⟨t, ht⟩, hθ ⟨t, ht⟩, ← hturn]
  rw [winding_eq_of_lift (by norm_num) (lift 0 f hf), winding_eq_of_lift (by norm_num) (lift 1 g hg)]

private lemma normalized_winding_eq {n : ℕ} (hn : 1 ≤ n) (p e : ℝ → GroupedRealMatrix n)
    (hp : IsAdmissible p 1) (he : IsExtension p e) :
    winding (fun t => spectralRotation (e t) ^ 2) 2 = winding (fun t => normalizedDet (e t) ^ 2) 2 := by
  obtain ⟨h, hh⟩ := (symplectic_polar_topology hn).2
  let E : WindingInterval → SymplecticSpace n := fun t => ⟨e t.val, he.1.2 t.val t.property⟩
  let deformation := fun x : unitInterval × WindingInterval => (polarDeform h (x.1, E x.2)).val
  have hE : Continuous E := (continuousOn_iff_continuous_domRestrict.mp he.1.1).subtype_mk _
  have hA : Continuous deformation := continuous_subtype_val.comp
    ((polarDeform_continuous h).comp (continuous_fst.prodMk (hE.comp continuous_snd)))
  have hS (x : unitInterval × WindingInterval) : IsSymplectic (deformation x) := (polarDeform h _).property
  have he0 : e 0 = 1 := (he.2.1 0 (by norm_num)).trans hp.2.1
  have hboundary (t : WindingInterval) (ht : e t.val = 1 ∨ e t.val = wPlus n ∨ e t.val = wMinus n)
      (s : unitInterval) : ∃ x y, deformation (s, t) = groupedDiagonal x y := by
    obtain ⟨d, a, hd, hda⟩ := endpoint_signedScale ht
    rw [show deformation (s, t) = (polarDeform h (s, E t)).val from rfl,
      polarDeform_signedScale h hh d a hd hda]
    exact ⟨_, _, rfl⟩
  have hleft := hboundary windingStart (Or.inl he0)
  have hright := hboundary windingEnd (Or.inr he.2.2.2)
  have hz (t : WindingInterval) : deformation (0, t) = e t.val := by
    change (polarDeform h (0, E t)).val = _
    rw [polarDeform_zero]
  have hone (t : WindingInterval) : IsUnitaryReal (deformation (1, t)) := by
    change IsUnitaryReal (polarDeform h (1, E t)).val
    rw [polarDeform_one h hh]
    exact (h (E t)).1.property
  let common (t : ℝ) := spectralRotation (deformation (1, projIcc 0 2 (by norm_num) t)) ^ 2
  have hc (t : WindingInterval) : spectralRotation (deformation (1, t)) ^ 2 = common t.val := by
    simp [common, projIcc_val]
  have hsquare (x : unitInterval × WindingInterval) : ‖normalizedDet (deformation x) ^ 2‖ = 1 := by
    rw [norm_pow, normalizedDet_norm _ (hS _), one_pow]
  have hdiagS (s : unitInterval) (t : WindingInterval) (ht : ∃ x y, deformation (s, t) = groupedDiagonal x y) :
      spectralRotation (deformation (s, t)) ^ 2 = 1 := by
    obtain ⟨x, y, hxy⟩ := ht
    rw [hxy, groupedDiagonal_as_diagonal, squaredRotation_of_real_diagonal]
  have hdiagN (s : unitInterval) (t : WindingInterval) (ht : ∃ x y, deformation (s, t) = groupedDiagonal x y) :
      normalizedDet (deformation (s, t)) ^ 2 = 1 := by
    obtain ⟨x, y, hxy⟩ := ht
    have hs := hS (s, t)
    rw [hxy] at hs ⊢
    exact normalizedDet_sq_of_groupedDiagonal x y hs
  have h₁ := winding_homotopy (f := fun t => spectralRotation (e t) ^ 2) (g := common)
    ((squaredRotation_continuousOn n).comp_continuous hA hS)
    (fun x => squaredRotation_norm (deformation x))
    (fun s => hdiagS s windingStart (hleft s)) (fun s => hdiagS s windingEnd (hright s))
    (fun t => congrArg (fun A => spectralRotation A ^ 2) (hz t)) hc
  have h₀ : Continuous (normalizedDet ∘ deformation) :=
    (normalizedDet_continuousOn n).comp_continuous hA hS
  have h₂ := winding_homotopy (f := fun t => normalizedDet (e t) ^ 2) (g := common)
    (h₀.pow 2)
    hsquare (fun s => hdiagN s windingStart (hleft s)) (fun s => hdiagN s windingEnd (hright s))
    (fun t => congrArg (fun A => normalizedDet A ^ 2) (hz t))
    (fun t => by
      change normalizedDet (deformation (1, t)) ^ 2 = common t.val
      rw [normalizedDet_eq_det_of_unitary _ (hone t), ← squaredRotation_eq_det_of_unitary _ (hone t)]
      exact hc t)
  exact h₁.trans h₂.symm

end QAlgorithms.Papers.Independent.Gap50repair.P01

open QAlgorithms.Papers.Independent.Gap50repair.P01
open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)

/-- Gutt's normalized complex determinant gives the winding number of any admissible extension. -/
theorem solution {n : ℕ} (hn : 1 ≤ n)
    (p e : ℝ → GroupedRealMatrix n) (hp : IsAdmissible p 1) (he : IsExtension p e) :
    (∀ A : GroupedRealMatrix n, IsSymplectic A →
      (complexLinearPart A).det ≠ 0 ∧ complexActionDet (complexLinearPart A) ≠ 0) ∧
    conleyZehnder p 1 = winding (fun t => normalizedDet (e t)^2) 2 := by
  refine ⟨part_invertible, ?_⟩
  have hunit : unitPath p 1 = p := by funext t; simp [unitPath]
  have hex : ∃ e', IsExtension p e' := ⟨e, he⟩
  have hchosen : IsExtension p (chosenExtension p) := by
    unfold chosenExtension
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  unfold conleyZehnder
  rw [hunit, classical_extension_degree_independence hn p (chosenExtension p) e hp hchosen he]
  exact normalized_winding_eq hn p e hp he
