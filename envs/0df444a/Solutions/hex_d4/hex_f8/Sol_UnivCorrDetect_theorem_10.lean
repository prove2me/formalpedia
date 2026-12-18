-- Prove2me | solution 1 for UnivCorrDetect.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:29:30.590318+00:00
-- url     : https://prove2.me/submissions/208f2165-88a8-4a75-bbf3-09d4531067a5

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic
import Definitions.hex_72.hex_5f.Def_UnivCorrDetect_PetzRenyi
import Theorems.hex_ba.hex_95.Thm_Matrix_hasDerivAt_trace_rpow_at_one
import Definitions.hex_8e.hex_0c.Def_DattaDiscord_mutualInfo
import Definitions.hex_0b.hex_93.Def_UnivCorrDetect_SRCode
import Theorems.hex_ae.hex_12.Thm_QAlgorithms_Papers_Independent_Gap48_P38_lemma4_hayashiNagaoka

open scoped ComplexOrder Kronecker

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace W357

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Matrix from an orthonormal basis (columns). -/
noncomputable def onbU (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) : Matrix.unitaryGroup n ℂ :=
  ⟨(EuclideanSpace.basisFun n ℂ).toBasis.toMatrix w.toBasis,
    (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary w⟩

theorem onbU_apply (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (i j : n) :
    (onbU w : Matrix n n ℂ) i j = (w j) i := rfl

theorem onbU_mulVec (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (j : n) :
    (onbU w : Matrix n n ℂ) *ᵥ Pi.single j 1 = ⇑(w j) := by
  ext i
  simp [mulVec_single_one, onbU_apply]

theorem star_onbU_mulVec (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (j : n) :
    (star (onbU w : Matrix n n ℂ)) *ᵥ ⇑(w j) = Pi.single j 1 := by
  rw [← onbU_mulVec, mulVec_mulVec, Unitary.coe_star_mul_self, one_mulVec]

/-- diagonalization from an orthonormal eigenbasis -/
theorem diag_of_onb (A : Matrix n n ℂ) (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (a : n → ℝ) (h : ∀ j, A *ᵥ ⇑(w j) = (a j : ℂ) • ⇑(w j)) :
    A = (onbU w : Matrix n n ℂ) * diagonal (fun i => (a i : ℂ)) * star (onbU w : Matrix n n ℂ) := by
  have key : star (onbU w : Matrix n n ℂ) * A * (onbU w : Matrix n n ℂ) =
      diagonal (fun i => (a i : ℂ)) := by
    apply Matrix.toEuclideanLin.injective <| (EuclideanSpace.basisFun n ℂ).toBasis.ext fun i ↦ ?_
    simp only [toLpLin_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, ← mulVec_mulVec,
      onbU_mulVec, h, Matrix.diagonal_mulVec_single, mulVec_smul, star_onbU_mulVec, mul_one]
    apply PiLp.ext fun j ↦ ?_
    simp [Pi.single_apply]
  have hU1 : (onbU w : Matrix n n ℂ) * star (onbU w : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self _
  calc A = ((onbU w : Matrix n n ℂ) * star (onbU w : Matrix n n ℂ)) * A *
        ((onbU w : Matrix n n ℂ) * star (onbU w : Matrix n n ℂ)) := by rw [hU1, one_mul, mul_one]
    _ = (onbU w : Matrix n n ℂ) * (star (onbU w : Matrix n n ℂ) * A * (onbU w : Matrix n n ℂ)) *
        star (onbU w : Matrix n n ℂ) := by simp only [mul_assoc]
    _ = _ := by rw [key]

set_option maxHeartbeats 1000000 in
/-- Simultaneous unitary diagonalization of commuting Hermitian matrices. -/
theorem sd (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : Commute A B) :
    ∃ (U : Matrix.unitaryGroup n ℂ) (a b : n → ℝ),
      A = (U : Matrix n n ℂ) * diagonal (fun i => (a i : ℂ)) * star (U : Matrix n n ℂ) ∧
      B = (U : Matrix n n ℂ) * diagonal (fun i => (b i : ℂ)) * star (U : Matrix n n ℂ) := by
  classical
  set T1 := toEuclideanLin A with hT1def
  set T2 := toEuclideanLin B with hT2def
  have hT1 : T1.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hT2 : T2.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
  have hc : Commute T1 T2 := by
    show T1 * T2 = T2 * T1
    have h1 : toEuclideanLin (A * B) = T1 * T2 := toLpLin_mul_same _ _ _
    have h2 : toEuclideanLin (B * A) = T2 * T1 := toLpLin_mul_same _ _ _
    rw [← h1, ← h2, hAB.eq]
  set V : ℂ × ℂ → Submodule ℂ (EuclideanSpace ℂ n) :=
    fun i => Module.End.eigenspace T1 i.2 ⊓ Module.End.eigenspace T2 i.1 with hVdef
  have hint : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_commute hT1 hT2 hc
  have hof : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ) :=
    LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hT1 hT2
  let _ : Fintype {i // V i ≠ ⊥} := hint.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hint' : DirectSum.IsInternal (fun i : {i // V i ≠ ⊥} => V i) :=
    DirectSum.isInternal_ne_bot_iff.mpr hint
  have hof' : OrthogonalFamily ℂ (fun i : {i // V i ≠ ⊥} => V i)
      (fun i => (V i).subtypeₗᵢ) := hof.comp Subtype.val_injective
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let w0 := hint'.subordinateOrthonormalBasis finrank_euclideanSpace hof'
  let w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n) := w0.reindex e
  let idx : n → ℂ × ℂ := fun j =>
    (hint'.subordinateOrthonormalBasisIndex finrank_euclideanSpace (e.symm j) hof').1
  have hmem : ∀ j, w j ∈ V (idx j) := fun j => by
    have := hint'.subordinateOrthonormalBasis_subordinate finrank_euclideanSpace (e.symm j) hof'
    simpa [w, w0, OrthonormalBasis.reindex_apply, idx] using this
  have hne : ∀ j, w j ≠ 0 := fun j => w.orthonormal.ne_zero j
  have hev1 : ∀ j, T1 (w j) = (idx j).2 • w j := fun j => by
    have := (hmem j)
    rw [hVdef, Submodule.mem_inf, Module.End.mem_eigenspace_iff] at this
    exact this.1
  have hev2 : ∀ j, T2 (w j) = (idx j).1 • w j := fun j => by
    have := (hmem j)
    rw [hVdef, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
      Module.End.mem_eigenspace_iff] at this
    exact this.2
  have hreal1 : ∀ j, (idx j).2 = (((idx j).2.re : ℝ) : ℂ) := fun j => by
    have hμ : Module.End.HasEigenvalue T1 (idx j).2 :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (hev1 j), hne j⟩
    exact (RCLike.conj_eq_iff_re.mp (hT1.conj_eigenvalue_eq_self hμ)).symm
  have hreal2 : ∀ j, (idx j).1 = (((idx j).1.re : ℝ) : ℂ) := fun j => by
    have hμ : Module.End.HasEigenvalue T2 (idx j).1 :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (hev2 j), hne j⟩
    exact (RCLike.conj_eq_iff_re.mp (hT2.conj_eigenvalue_eq_self hμ)).symm
  refine ⟨onbU w, fun j => (idx j).2.re, fun j => (idx j).1.re, ?_, ?_⟩
  · apply diag_of_onb
    intro j
    have := congrArg (fun v => WithLp.ofLp v) (hev1 j)
    simp only [hT1def, toLpLin_apply] at this
    rw [← hreal1 j]
    simpa using this
  · apply diag_of_onb
    intro j
    have := congrArg (fun v => WithLp.ofLp v) (hev2 j)
    simp only [hT2def, toLpLin_apply] at this
    rw [← hreal2 j]
    simpa using this

theorem aeval_diag (d : n → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (diagonal (fun i => (d i : ℂ))) p =
      diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) := by
  have h1 : diagonal (fun i => (d i : ℂ)) = diagonalAlgHom ℝ (fun i => (d i : ℂ)) := rfl
  rw [h1, Polynomial.aeval_algHom_apply]
  show diagonal _ = _
  congr 1
  funext i
  have h2 : (Polynomial.aeval (fun i => (d i : ℂ)) p) i =
      Polynomial.aeval (d i : ℂ) p := by
    have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : n => ℂ) i)
      (fun i => (d i : ℂ)) p
    simpa using this.symm
  rw [h2]
  have h3 : ((d i : ℝ) : ℂ) = algebraMap ℝ ℂ (d i) := rfl
  rw [h3, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  rfl

theorem aeval_conj (U : Matrix.unitaryGroup n ℂ) (M : Matrix n n ℂ) (p : Polynomial ℝ) :
    Polynomial.aeval ((U : Matrix n n ℂ) * M * star (U : Matrix n n ℂ)) p =
      (U : Matrix n n ℂ) * Polynomial.aeval M p * star (U : Matrix n n ℂ) := by
  have := Polynomial.aeval_algHom_apply
    ((Unitary.conjStarAlgAut ℝ (Matrix n n ℂ) U).toAlgEquiv.toAlgHom) M p
  simpa using this

/-- cfc of a unitarily diagonalized Hermitian matrix. -/
theorem cfc_udiag (A : Matrix n n ℂ) (hA : A.IsHermitian) (U : Matrix.unitaryGroup n ℂ)
    (d : n → ℝ)
    (h : A = (U : Matrix n n ℂ) * diagonal (fun i => (d i : ℂ)) * star (U : Matrix n n ℂ))
    (f : ℝ → ℝ) :
    cfc f A = (U : Matrix n n ℂ) * diagonal (fun i => (f (d i) : ℂ)) *
      star (U : Matrix n n ℂ) := by
  classical
  set s : Finset ℝ := Finset.univ.image d ∪ Finset.univ.image hA.eigenvalues with hs
  set p : Polynomial ℝ := Lagrange.interpolate s id f with hpdef
  have hp : ∀ x ∈ s, p.eval x = f x := fun x hx => by
    have := Lagrange.eval_interpolate_at_node (r := f) (v := id) (s := s)
      (Set.injOn_id _) hx
    exact this
  have h1 : cfc f A = cfc (fun x => p.eval x) A := by
    rw [hA.cfc_eq, hA.cfc_eq]
    unfold IsHermitian.cfc
    congr 2
    funext i
    simp only [Function.comp_apply]
    rw [hp]
    simp [hs]
  rw [h1, cfc_polynomial p A hA.isSelfAdjoint]
  conv_lhs => rw [h]
  rw [aeval_conj, aeval_diag]
  have hfun : (fun i => ((p.eval (d i) : ℝ) : ℂ)) = (fun i => (f (d i) : ℂ)) := by
    funext i; rw [hp]; simp [hs]
  rw [hfun]

/-! ## unitary-diagonal calculus -/

noncomputable def ud (U : Matrix.unitaryGroup n ℂ) (x : n → ℝ) : Matrix n n ℂ :=
  (U : Matrix n n ℂ) * diagonal (fun i => (x i : ℂ)) * star (U : Matrix n n ℂ)

section UD
variable (U : Matrix.unitaryGroup n ℂ)

theorem su : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
theorem us : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U

theorem ud_mul (x y : n → ℝ) : ud U x * ud U y = ud U (fun i => x i * y i) := by
  unfold ud
  have h : (U : Matrix n n ℂ) * diagonal (fun i => (x i : ℂ)) * star (U : Matrix n n ℂ) *
      ((U : Matrix n n ℂ) * diagonal (fun i => (y i : ℂ)) * star (U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * (diagonal (fun i => (x i : ℂ)) * (star (U : Matrix n n ℂ) *
        (U : Matrix n n ℂ)) * diagonal (fun i => (y i : ℂ))) * star (U : Matrix n n ℂ) := by
    simp only [mul_assoc]
  rw [h, su, mul_one, diagonal_mul_diagonal]
  congr 2
  funext i
  push_cast; ring

theorem ud_add (x y : n → ℝ) : ud U x + ud U y = ud U (fun i => x i + y i) := by
  unfold ud
  rw [← add_mul, ← mul_add, diagonal_add]
  congr 3
  funext i; push_cast; ring

theorem ud_sub (x y : n → ℝ) : ud U x - ud U y = ud U (fun i => x i - y i) := by
  unfold ud
  rw [← sub_mul, ← mul_sub, diagonal_sub]
  congr 3
  funext i; push_cast; ring

theorem ud_smul (c : ℝ) (x : n → ℝ) : (c : ℂ) • ud U x = ud U (fun i => c * x i) := by
  unfold ud
  have h : diagonal (fun i => ((c * x i : ℝ) : ℂ)) = (c : ℂ) • diagonal (fun i => (x i : ℂ)) := by
    rw [← diagonal_smul]; congr 1; funext i; simp
  show _ = (U : Matrix n n ℂ) * diagonal (fun i => ((c * x i : ℝ) : ℂ)) * star (U : Matrix n n ℂ)
  rw [h, mul_smul_comm, smul_mul_assoc]

theorem ud_one : ud U (fun _ => 1) = 1 := by
  unfold ud
  simp

theorem trace_ud (x : n → ℝ) : (ud U x).trace = ∑ i, (x i : ℂ) := by
  unfold ud
  rw [trace_mul_cycle, su, one_mul, trace_diagonal]

theorem ud_herm (x : n → ℝ) : (ud U x).IsHermitian := by
  unfold ud
  simp [IsHermitian, conjTranspose_mul, mul_assoc, diagonal_conjTranspose,
    Matrix.star_eq_conjTranspose]
  congr 3
  funext i
  simp

theorem ud_psd (x : n → ℝ) (hx : ∀ i, 0 ≤ x i) : (ud U x).PosSemidef := by
  unfold ud
  have hd : (diagonal (fun i => (x i : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast hx i)
  have := hd.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  simpa [Matrix.star_eq_conjTranspose] using this

theorem ud_conj (x : n → ℝ) :
    star (U : Matrix n n ℂ) * ud U x * (U : Matrix n n ℂ) = diagonal (fun i => (x i : ℂ)) := by
  unfold ud
  have h : star (U : Matrix n n ℂ) * ((U : Matrix n n ℂ) * diagonal (fun i => (x i : ℂ)) *
      star (U : Matrix n n ℂ)) * (U : Matrix n n ℂ) = (star (U : Matrix n n ℂ) *
      (U : Matrix n n ℂ)) * diagonal (fun i => (x i : ℂ)) * (star (U : Matrix n n ℂ) *
      (U : Matrix n n ℂ)) := by simp only [mul_assoc]
  rw [h, su, one_mul, mul_one]

theorem ud_psd_iff (x : n → ℝ) (h : (ud U x).PosSemidef) (i : n) : 0 ≤ x i := by
  have h2 := h.conjTranspose_mul_mul_same (U : Matrix n n ℂ)
  rw [← Matrix.star_eq_conjTranspose, ud_conj] at h2
  have := h2.diag_nonneg (i := i)
  simpa using this

end UD

/-- every Hermitian matrix is unitarily diagonal -/
theorem herm_ud {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = ud hA.eigenvectorUnitary hA.eigenvalues := by
  conv_lhs => rw [hA.spectral_theorem]
  rfl

theorem trace_psd_mul_nonneg {ρ M : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hM : M.PosSemidef) :
    0 ≤ (ρ * M).trace.re := by
  set V := hM.1.eigenvectorUnitary
  have hMe : M = ud V hM.1.eigenvalues := herm_ud hM.1
  rw [hMe]
  unfold ud
  rw [show ρ * ((V : Matrix n n ℂ) * diagonal (fun i => (hM.1.eigenvalues i : ℂ)) *
      star (V : Matrix n n ℂ)) = (ρ * (V : Matrix n n ℂ)) * diagonal (fun i =>
        (hM.1.eigenvalues i : ℂ)) * star (V : Matrix n n ℂ) by simp only [mul_assoc]]
  rw [trace_mul_cycle]
  rw [show star (V : Matrix n n ℂ) * (ρ * (V : Matrix n n ℂ)) =
    star (V : Matrix n n ℂ) * ρ * (V : Matrix n n ℂ) by simp only [mul_assoc]]
  have hN := hρ.conjTranspose_mul_mul_same (V : Matrix n n ℂ)
  rw [← Matrix.star_eq_conjTranspose] at hN
  simp only [trace, diag_apply, mul_diagonal, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have h1 := hN.diag_nonneg (i := i)
  have h2 := hM.eigenvalues_nonneg i
  have h3 : 0 ≤ (star (V : Matrix n n ℂ) * ρ * (V : Matrix n n ℂ)) i i *
      (hM.1.eigenvalues i : ℂ) := mul_nonneg h1 (by exact_mod_cast h2)
  exact (Complex.nonneg_iff.mp h3).1

theorem psd_sub_eps {A : Matrix n n ℂ} (U : Matrix.unitaryGroup n ℂ) (a : n → ℝ)
    (hA : A = ud U a) (ε : ℝ) (h : (A - (ε : ℂ) • 1).PosSemidef) (i : n) : ε ≤ a i := by
  have : A - (ε : ℂ) • 1 = ud U (fun i => a i - ε) := by
    rw [hA, ← ud_one U, ud_smul, ud_sub]
    congr 1; funext j; ring
  rw [this] at h
  have := ud_psd_iff U _ h i
  linarith

theorem real_ineq_j1 (a b c t : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (ht0 : 0 < t) :
    0 ≤ c ^ t * (a ^ (-t) * b ^ t) - (1 - if 0 ≤ a - c * b then (1:ℝ) else 0) := by
  split_ifs with h
  · have : 0 ≤ c ^ t * (a ^ (-t) * b ^ t) := by positivity
    linarith
  · rw [not_le] at h
    have hcb : a < c * b := by linarith
    have hb' : 0 < b := by
      by_contra hb0; rw [not_lt] at hb0
      have : b = 0 := le_antisymm hb0 hb
      rw [this] at hcb; linarith
    have key : c ^ t * (a ^ (-t) * b ^ t) = (c * b / a) ^ t := by
      rw [Real.div_rpow (by positivity) ha.le, Real.mul_rpow hc.le hb, Real.rpow_neg ha.le]
      field_simp
    rw [key]
    have h1 : 1 ≤ c * b / a := by rw [le_div_iff₀ ha]; linarith
    have := Real.one_le_rpow h1 ht0.le
    linarith

theorem real_ineq_j2 (r a D t : ℝ) (hr : 0 ≤ r) (ha : 0 < a) (hD : 0 < D) (hrD : r ≤ D * a)
    (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ D ^ t * r ^ (1 - t) - r * a ^ (-t) := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith)]; simp
  · have key : r * a ^ (-t) = r ^ (1 - t) * (r / a) ^ t := by
      rw [Real.div_rpow h.le ha.le, Real.rpow_neg ha.le]
      have : r = r ^ (1 - t) * r ^ t := by
        rw [← Real.rpow_add h]; simp
      conv_lhs => rw [this]
      field_simp
    rw [key]
    have h1 : r / a ≤ D := by rw [div_le_iff₀ ha]; linarith
    have h2 : (r / a) ^ t ≤ D ^ t := Real.rpow_le_rpow (by positivity) h1 ht0.le
    have h3 : 0 ≤ r ^ (1 - t) := by positivity
    nlinarith

/-- J1: the Neyman–Pearson projector for commuting matrices. -/
theorem j1 (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.PosSemidef) (hAB : Commute A B)
    (εA : ℝ) (hεA : 0 < εA) (hApos : (A - (εA : ℂ) • 1).PosSemidef)
    (c t : ℝ) (hc : 0 < c) (ht0 : 0 < t) :
    (cfc (fun x : ℝ => if 0 ≤ x then (1:ℝ) else 0) (A - (c : ℂ) • B)).PosSemidef ∧
    (1 - cfc (fun x : ℝ => if 0 ≤ x then (1:ℝ) else 0) (A - (c : ℂ) • B)).PosSemidef ∧
    (((c ^ t : ℝ) : ℂ) • (cfc (fun x : ℝ => x ^ (-t)) A * cfc (fun x : ℝ => x ^ t) B) -
      (1 - cfc (fun x : ℝ => if 0 ≤ x then (1:ℝ) else 0) (A - (c : ℂ) • B))).PosSemidef ∧
    (B * cfc (fun x : ℝ => if 0 ≤ x then (1:ℝ) else 0) (A - (c : ℂ) • B)).trace.re ≤
      c⁻¹ * A.trace.re := by
  obtain ⟨U, a, b, hAe, hBe⟩ := sd A B hA hB.1 hAB
  have hA' : A = ud U a := hAe
  have hB' : B = ud U b := hBe
  have ha : ∀ i, εA ≤ a i := psd_sub_eps U a hA' εA hApos
  have hb : ∀ i, 0 ≤ b i := fun i => ud_psd_iff U b (hB' ▸ hB) i
  have hD : A - (c : ℂ) • B = ud U (fun i => a i - c * b i) := by
    rw [hA', hB', ud_smul, ud_sub]
  have hDh : (A - (c : ℂ) • B).IsHermitian := hD ▸ ud_herm U _
  set ind : ℝ → ℝ := fun x => if 0 ≤ x then (1:ℝ) else 0 with hind
  have hQ : cfc ind (A - (c : ℂ) • B) = ud U (fun i => ind (a i - c * b i)) :=
    cfc_udiag _ hDh U _ hD ind
  have hAt : cfc (fun x : ℝ => x ^ (-t)) A = ud U (fun i => a i ^ (-t)) :=
    cfc_udiag _ hA U _ hA' _
  have hBt : cfc (fun x : ℝ => x ^ t) B = ud U (fun i => b i ^ t) :=
    cfc_udiag _ hB.1 U _ hB' _
  rw [hQ, hAt, hBt]
  refine ⟨ud_psd U _ (fun i => by simp only [hind]; split_ifs <;> norm_num), ?_, ?_, ?_⟩
  · rw [← ud_one U, ud_sub]
    exact ud_psd U _ (fun i => by simp only [hind]; split_ifs <;> norm_num)
  · rw [ud_mul, ud_smul, ← ud_one U, ud_sub, ud_sub]
    exact ud_psd U _ (fun i => real_ineq_j1 (a i) (b i) c t (lt_of_lt_of_le hεA (ha i)) (hb i)
      hc ht0)
  · rw [hB', ud_mul, hA', trace_ud, trace_ud, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [hind]
    split_ifs with h
    · simp only [mul_one, Complex.ofReal_re]
      rw [le_inv_mul_iff₀ hc]; linarith
    · simp only [mul_zero, Complex.ofReal_zero, Complex.zero_re]
      have := lt_of_lt_of_le hεA (ha i)
      simp only [Complex.ofReal_re]; positivity

/-- J2: `ρ A^{-t} ≤ D^t ρ^{1-t}` for commuting `ρ ≤ D A`. -/
theorem j2 (ρ A : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hA : A.IsHermitian) (hρA : Commute ρ A)
    (εA : ℝ) (hεA : 0 < εA) (hApos : (A - (εA : ℂ) • 1).PosSemidef)
    (D : ℝ) (hD : 0 < D) (hdom : ((D : ℂ) • A - ρ).PosSemidef) (t : ℝ) (ht0 : 0 < t)
    (ht1 : t < 1) :
    (((D ^ t : ℝ) : ℂ) • cfc (fun x : ℝ => x ^ (1 - t)) ρ -
      ρ * cfc (fun x : ℝ => x ^ (-t)) A).PosSemidef := by
  obtain ⟨U, r, a, hρe, hAe⟩ := sd ρ A hρ.1 hA hρA
  have hρ' : ρ = ud U r := hρe
  have hA' : A = ud U a := hAe
  have ha : ∀ i, εA ≤ a i := psd_sub_eps U a hA' εA hApos
  have hr : ∀ i, 0 ≤ r i := fun i => ud_psd_iff U r (hρ' ▸ hρ) i
  have hdom' : ∀ i, r i ≤ D * a i := by
    intro i
    have h1 : (D : ℂ) • A - ρ = ud U (fun i => D * a i - r i) := by
      rw [hA', hρ', ud_smul, ud_sub]
    rw [h1] at hdom
    have := ud_psd_iff U _ hdom i
    linarith
  have hρt : cfc (fun x : ℝ => x ^ (1 - t)) ρ = ud U (fun i => r i ^ (1 - t)) :=
    cfc_udiag _ hρ.1 U _ hρ' _
  have hAt : cfc (fun x : ℝ => x ^ (-t)) A = ud U (fun i => a i ^ (-t)) :=
    cfc_udiag _ hA U _ hA' _
  rw [hρt, hAt, hρ', ud_mul, ud_smul, ud_sub]
  exact ud_psd U _ (fun i => real_ineq_j2 (r i) (a i) D t (hr i) (lt_of_lt_of_le hεA (ha i)) hD
    (hdom' i) ht0 ht1)


/-! ## tensor products -/

section TP
variable {a : Type} [Fintype a] [DecidableEq a]

open UnivCorrDetect

theorem tensorProd_mul {m : ℕ} (A B : Fin m → Matrix a a ℂ) :
    tensorProd (fun k => A k * B k) = tensorProd A * tensorProd B := by
  ext i j
  simp only [tensorProd, of_apply, mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_mul_distrib]

theorem tensorProd_conjTranspose {m : ℕ} (A : Fin m → Matrix a a ℂ) :
    (tensorProd A)ᴴ = tensorProd (fun k => (A k)ᴴ) := by
  ext i j
  simp [tensorProd, conjTranspose_apply, star_prod]

theorem tensorProd_diagonal {m : ℕ} (d : Fin m → a → ℂ) :
    tensorProd (fun k => diagonal (d k)) = diagonal (fun i => ∏ k, d k (i k)) := by
  ext i j
  simp only [tensorProd, of_apply, diagonal_apply]
  rw [Finset.prod_ite_zero]
  by_cases h : i = j
  · subst h; simp
  · have : ¬ ∀ k, i k = j k := fun hk => h (funext hk)
    simp [this, h]

theorem tensorProd_one {m : ℕ} : tensorProd (fun _ : Fin m => (1 : Matrix a a ℂ)) = 1 := by
  have := tensorProd_diagonal (a := a) (m := m) (fun _ => fun _ => (1:ℂ))
  rw [diagonal_one] at this
  rw [this]; simp

noncomputable def tensorU {m : ℕ} (U : Fin m → Matrix.unitaryGroup a ℂ) :
    Matrix.unitaryGroup (Fin m → a) ℂ :=
  ⟨tensorProd (fun k => (U k : Matrix a a ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 : star (tensorProd (fun k => (U k : Matrix a a ℂ))) =
        tensorProd (fun k => star (U k : Matrix a a ℂ)) := by
      rw [Matrix.star_eq_conjTranspose, tensorProd_conjTranspose]; rfl
    rw [h1, ← tensorProd_mul (a := a)]
    have h2 : (fun k => (U k : Matrix a a ℂ) * star (U k : Matrix a a ℂ)) = fun _ => 1 :=
      funext fun k => Unitary.coe_mul_star_self (U k)
    rw [h2]; exact tensorProd_one⟩

theorem tensorProd_ud {m : ℕ} (U : Fin m → Matrix.unitaryGroup a ℂ) (d : Fin m → a → ℝ) :
    tensorProd (fun k => ud (U k) (d k)) = ud (tensorU U) (fun i => ∏ k, d k (i k)) := by
  unfold ud
  rw [tensorProd_mul (fun k => (U k : Matrix a a ℂ) * diagonal (fun i => (d k i : ℂ)))
    (fun k => star (U k : Matrix a a ℂ))]
  rw [tensorProd_mul (fun k => (U k : Matrix a a ℂ)) (fun k => diagonal (fun i => (d k i : ℂ)))]
  rw [tensorProd_diagonal]
  have e2 : tensorProd (fun k => star (U k : Matrix a a ℂ)) =
      star ((tensorU U : Matrix (Fin m → a) (Fin m → a) ℂ)) := by
    show _ = star (tensorProd (fun k => (U k : Matrix a a ℂ)))
    rw [Matrix.star_eq_conjTranspose, tensorProd_conjTranspose]; rfl
  rw [e2]
  congr 3
  funext i; push_cast; rfl

theorem tensorProd_eq_ud {m : ℕ} (ρ : Fin m → Matrix a a ℂ) (hρ : ∀ k, (ρ k).IsHermitian) :
    tensorProd ρ = ud (tensorU (fun k => (hρ k).eigenvectorUnitary))
      (fun i => ∏ k, (hρ k).eigenvalues (i k)) := by
  rw [← tensorProd_ud]; congr 1; funext k; exact herm_ud (hρ k)

theorem tensorProd_psd {m : ℕ} (ρ : Fin m → Matrix a a ℂ) (hρ : ∀ k, (ρ k).PosSemidef) :
    (tensorProd ρ).PosSemidef := by
  rw [tensorProd_eq_ud ρ (fun k => (hρ k).1)]
  exact ud_psd _ _ (fun i => Finset.prod_nonneg (fun k _ => (hρ k).eigenvalues_nonneg _))

theorem cfc_tensorProd_rpow {m : ℕ} (ρ : Fin m → Matrix a a ℂ) (hρ : ∀ k, (ρ k).PosSemidef)
    (s : ℝ) :
    cfc (fun x : ℝ => x ^ s) (tensorProd ρ) =
      tensorProd (fun k => cfc (fun x : ℝ => x ^ s) (ρ k)) := by
  have hT := tensorProd_eq_ud ρ (fun k => (hρ k).1)
  rw [cfc_udiag _ (hT ▸ ud_herm _ _) _ _ hT]
  have : ∀ k, cfc (fun x : ℝ => x ^ s) (ρ k) =
      ud (hρ k).1.eigenvectorUnitary (fun i => (hρ k).1.eigenvalues i ^ s) := fun k =>
    cfc_udiag _ (hρ k).1 _ _ (herm_ud (hρ k).1) _
  rw [show (fun k => cfc (fun x : ℝ => x ^ s) (ρ k)) = fun k =>
      ud (hρ k).1.eigenvectorUnitary (fun i => (hρ k).1.eigenvalues i ^ s) from funext this]
  rw [tensorProd_ud]
  unfold ud
  congr 3
  funext i
  congr 1
  beta_reduce
  rw [Real.finsetProd_rpow]
  intro k _; exact (hρ k).eigenvalues_nonneg _

theorem trace_tensorProd {m : ℕ} (A : Fin m → Matrix a a ℂ) :
    (tensorProd A).trace = ∏ k, (A k).trace := by
  simp only [trace, diag_apply, tensorProd, of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem sum_tensorProd {m : ℕ} {X : Type*} [Fintype X] (p : X → ℝ) (M : X → Matrix a a ℂ) :
    ∑ x : Fin m → X, ((∏ k, p (x k) : ℝ) : ℂ) • tensorProd (fun k => M (x k)) =
      tensorPow (∑ y, (p y : ℂ) • M y) m := by
  ext i j
  simp only [tensorPow, tensorProd, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro x _
  push_cast
  rw [Finset.prod_mul_distrib]

end TP

/-! ## Hölder -/

theorem trace_ud_mul_ud (V U : Matrix.unitaryGroup n ℂ) (x y : n → ℝ) :
    (ud V x * ud U y).trace.re =
      ∑ i, ∑ j, x i * y j * ‖(star (V : Matrix n n ℂ) * (U : Matrix n n ℂ)) i j‖ ^ 2 := by
  set W := star (V : Matrix n n ℂ) * (U : Matrix n n ℂ) with hW
  have e : (ud V x * ud U y).trace = (diagonal (fun i => (x i : ℂ)) * W *
      diagonal (fun i => (y i : ℂ)) * star W).trace := by
    unfold ud
    rw [hW, star_mul, star_star]
    rw [show (V : Matrix n n ℂ) * diagonal (fun i => (x i : ℂ)) * star (V : Matrix n n ℂ) *
      ((U : Matrix n n ℂ) * diagonal (fun i => (y i : ℂ)) * star (U : Matrix n n ℂ)) =
      (V : Matrix n n ℂ) * (diagonal (fun i => (x i : ℂ)) * star (V : Matrix n n ℂ) *
      (U : Matrix n n ℂ) * diagonal (fun i => (y i : ℂ)) * star (U : Matrix n n ℂ)) by
        simp only [mul_assoc]]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  rw [e]
  simp only [trace, diag_apply]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [mul_diagonal, diagonal_mul, Matrix.star_apply]
  have h1 : W i j * star (W i j) = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show (x i : ℂ) * W i j * (y j : ℂ) * star (W i j) =
    (x i : ℂ) * (y j : ℂ) * (W i j * star (W i j)) by ring, h1]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]

theorem unitary_row (U : Matrix.unitaryGroup n ℂ) (i : n) :
    ∑ j, ‖(U : Matrix n n ℂ) i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Unitary.coe_mul_star_self U) i) i
  rw [mul_apply, one_apply_eq] at h
  have h2 : ∀ j, (U : Matrix n n ℂ) i j * star (U : Matrix n n ℂ) j i =
      ((‖(U : Matrix n n ℂ) i j‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : (∑ j, ((‖(U : Matrix n n ℂ) i j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← h]; apply Finset.sum_congr rfl; intro j _; exact (h2 j).symm
  exact_mod_cast h3

theorem unitary_col (U : Matrix.unitaryGroup n ℂ) (j : n) :
    ∑ i, ‖(U : Matrix n n ℂ) i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Unitary.coe_star_mul_self U) j) j
  rw [mul_apply, one_apply_eq] at h
  have h2 : ∀ i, star (U : Matrix n n ℂ) j i * (U : Matrix n n ℂ) i j =
      ((‖(U : Matrix n n ℂ) i j‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [Matrix.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have h3 : (∑ i, ((‖(U : Matrix n n ℂ) i j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← h]; apply Finset.sum_congr rfl; intro i _; exact (h2 i).symm
  exact_mod_cast h3

theorem holder_ds (x s : n → ℝ) (w : n → n → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∀ j, 0 ≤ s j)
    (hw : ∀ i j, 0 ≤ w i j) (hrow : ∀ i, ∑ j, w i j = 1) (hcol : ∀ j, ∑ i, w i j = 1)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∑ i, ∑ j, x i * s j ^ t * w i j ≤
      (∑ i, x i ^ (1 / (1 - t))) ^ (1 - t) * (∑ j, s j) ^ t := by
  set p := 1 / (1 - t) with hp
  set q := 1 / t with hq
  have hp0 : 0 < p := by rw [hp]; apply div_pos one_pos; linarith
  have hq0 : 0 < q := by rw [hq]; exact div_pos one_pos ht0
  have hpq : p.HolderConjugate q := ⟨by rw [hp, hq]; simp, hp0, hq0⟩
  let f : n × n → ℝ := fun ij => x ij.1 * w ij.1 ij.2 ^ (1 - t)
  let g : n × n → ℝ := fun ij => s ij.2 ^ t * w ij.1 ij.2 ^ t
  have hfg : ∀ i j, x i * s j ^ t * w i j = f (i, j) * g (i, j) := by
    intro i j; simp only [f, g]
    have : w i j = w i j ^ (1 - t) * w i j ^ t := by
      rw [← Real.rpow_add' (hw i j) (by linarith)]; simp
    conv_lhs => rw [this]
    ring
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := f) (g := g) hpq
    (fun ij _ => mul_nonneg (hx _) (Real.rpow_nonneg (hw _ _) _))
    (fun ij _ => mul_nonneg (Real.rpow_nonneg (hs _) _) (Real.rpow_nonneg (hw _ _) _))
  have hsum1 : ∑ i, ∑ j, x i * s j ^ t * w i j = ∑ ij : n × n, f ij * g ij := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [hfg]
  have hsumf : ∑ ij : n × n, f ij ^ p = ∑ i, x i ^ p := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl; intro i _
    calc ∑ j, f (i, j) ^ p = ∑ j, x i ^ p * w i j := by
          apply Finset.sum_congr rfl; intro j _
          simp only [f]
          rw [Real.mul_rpow (hx i) (Real.rpow_nonneg (hw i j) _), ← Real.rpow_mul (hw i j)]
          rw [show (1 - t) * p = 1 by
            rw [hp, mul_one_div, div_self (by linarith : (0:ℝ) < 1 - t).ne']]
          simp
      _ = x i ^ p := by rw [← Finset.mul_sum, hrow i, mul_one]
  have hsumg : ∑ ij : n × n, g ij ^ q = ∑ j, s j := by
    rw [← Finset.univ_product_univ, Finset.sum_product_right]
    apply Finset.sum_congr rfl; intro j _
    calc ∑ i, g (i, j) ^ q = ∑ i, s j * w i j := by
          apply Finset.sum_congr rfl; intro i _
          simp only [g]
          rw [Real.mul_rpow (Real.rpow_nonneg (hs j) _) (Real.rpow_nonneg (hw i j) _),
            ← Real.rpow_mul (hs j), ← Real.rpow_mul (hw i j)]
          rw [show t * q = 1 by rw [hq, mul_one_div, div_self ht0.ne']]
          simp
      _ = s j := by rw [← Finset.mul_sum, hcol j, mul_one]
  rw [hsum1]
  calc _ ≤ _ := hH
    _ = _ := by
      rw [hsumf, hsumg]
      congr 2
      · rw [hp]; field_simp
      · rw [hq]; field_simp

/-- matrix Hölder: `Tr[X σ^t] ≤ (Tr X^{1/(1-t)})^{1-t} (Tr σ)^t`. -/
theorem holder_trace (X σ : Matrix n n ℂ) (hX : X.PosSemidef) (hσ : σ.PosSemidef)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (X * cfc (fun x : ℝ => x ^ t) σ).trace.re ≤
      ((cfc (fun x : ℝ => x ^ (1 / (1 - t))) X).trace.re) ^ (1 - t) * (σ.trace.re) ^ t := by
  set V := hX.1.eigenvectorUnitary
  set U := hσ.1.eigenvectorUnitary
  have hXe : X = ud V hX.1.eigenvalues := herm_ud hX.1
  have hσe : σ = ud U hσ.1.eigenvalues := herm_ud hσ.1
  have hc1 : cfc (fun x : ℝ => x ^ t) σ = ud U (fun j => hσ.1.eigenvalues j ^ t) :=
    cfc_udiag _ hσ.1 U _ hσe _
  have hc2 : cfc (fun x : ℝ => x ^ (1 / (1 - t))) X =
      ud V (fun j => hX.1.eigenvalues j ^ (1 / (1 - t))) := cfc_udiag _ hX.1 V _ hXe _
  have hs1 : σ.trace.re = ∑ j, hσ.1.eigenvalues j := by
    conv_lhs => rw [hσe]
    rw [trace_ud, Complex.re_sum]; simp
  rw [hc1, hc2, trace_ud, Complex.re_sum, hs1]
  simp only [Complex.ofReal_re]
  conv_lhs => rw [hXe]
  rw [trace_ud_mul_ud]
  set W := star (V : Matrix n n ℂ) * (U : Matrix n n ℂ)
  have hWU : W ∈ Matrix.unitaryGroup n ℂ := Submonoid.mul_mem _ (Unitary.star_mem V.2) U.2
  exact holder_ds hX.1.eigenvalues hσ.1.eigenvalues (fun i j => ‖W i j‖ ^ 2)
    hX.eigenvalues_nonneg hσ.eigenvalues_nonneg (fun i j => by positivity)
    (fun i => unitary_row ⟨W, hWU⟩ i) (fun j => unitary_col ⟨W, hWU⟩ j) t ht0 ht1


/-! ## permutation operators and universal states -/

section Perm
variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

def permM (π : Equiv.Perm (Fin m)) : Matrix (Fin m → D) (Fin m → D) ℂ :=
  of fun f g => if g = f ∘ π then 1 else 0

theorem permM_mul (π τ : Equiv.Perm (Fin m)) :
    (permM π : Matrix (Fin m → D) (Fin m → D) ℂ) * permM τ = permM (π * τ) := by
  ext f h
  simp only [permM, mul_apply, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Equiv.Perm.coe_mul]
  rfl

theorem permM_one : (permM (1 : Equiv.Perm (Fin m)) : Matrix (Fin m → D) (Fin m → D) ℂ) = 1 := by
  ext f g
  simp only [permM, of_apply, one_apply, Equiv.Perm.coe_one, Function.comp_id]
  by_cases h : f = g
  · simp [h]
  · simp [h, Ne.symm h]

theorem permM_conjTranspose (π : Equiv.Perm (Fin m)) :
    (permM π : Matrix (Fin m → D) (Fin m → D) ℂ)ᴴ = permM π⁻¹ := by
  ext f g
  simp only [permM, conjTranspose_apply, of_apply]
  have : (f = g ∘ π) ↔ (g = f ∘ ⇑π⁻¹) := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  by_cases h : f = g ∘ π
  · rw [if_pos h, if_pos (this.mp h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]; simp

theorem permM_mulVec (π : Equiv.Perm (Fin m)) (w : (Fin m → D) → ℂ) (f : Fin m → D) :
    ((permM π : Matrix (Fin m → D) (Fin m → D) ℂ) *ᵥ w) f = w (f ∘ π) := by
  simp only [permM, mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

theorem trace_permM_conj (π τ : Equiv.Perm (Fin m)) :
    (permM (τ * π * τ⁻¹) : Matrix (Fin m → D) (Fin m → D) ℂ).trace =
      (permM π : Matrix (Fin m → D) (Fin m → D) ℂ).trace := by
  rw [← permM_mul, ← permM_mul, trace_mul_cycle, permM_mul (D := D) τ⁻¹ τ, inv_mul_cancel,
    permM_one, one_mul]

end Perm

section Group
variable {K : Type} [Fintype K] [DecidableEq K] {m : ℕ}

/-- the stabilizer of a colouring -/
def Gc (c : Fin m → K) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter (fun π => c ∘ π = c)

theorem mem_Gc {c : Fin m → K} {π : Equiv.Perm (Fin m)} : π ∈ Gc c ↔ c ∘ π = c := by
  simp [Gc]

theorem one_mem_Gc (c : Fin m → K) : (1 : Equiv.Perm (Fin m)) ∈ Gc c := by
  rw [mem_Gc]; rfl

theorem mul_mem_Gc {c : Fin m → K} {π τ : Equiv.Perm (Fin m)} (hπ : π ∈ Gc c) (hτ : τ ∈ Gc c) :
    π * τ ∈ Gc c := by
  rw [mem_Gc] at *
  rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hπ, hτ]

theorem inv_mem_Gc {c : Fin m → K} {π : Equiv.Perm (Fin m)} (hπ : π ∈ Gc c) : π⁻¹ ∈ Gc c := by
  rw [mem_Gc] at *
  funext i
  have := congrFun hπ (π⁻¹ i)
  simp only [Function.comp_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
  simp only [Function.comp_apply, Equiv.Perm.inv_def]
  exact this.symm

theorem card_Gc_pos (c : Fin m → K) : 0 < (Gc c).card :=
  Finset.card_pos.mpr ⟨1, one_mem_Gc c⟩

end Group

section Xi
variable {K : Type} [Fintype K] [DecidableEq K] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

/-- the averaging projector over the stabilizer of `c` -/
noncomputable def Xi (c : Fin m → K) : Matrix (Fin m → D) (Fin m → D) ℂ :=
  (1 / ((Gc c).card : ℂ)) • ∑ π ∈ Gc c, permM π

theorem sum_Gc_reindex_mul (c : Fin m → K) {π : Equiv.Perm (Fin m)} (hπ : π ∈ Gc c)
    (F : Equiv.Perm (Fin m) → Matrix (Fin m → D) (Fin m → D) ℂ) :
    ∑ τ ∈ Gc c, F (π * τ) = ∑ τ ∈ Gc c, F τ := by
  apply Finset.sum_nbij' (fun τ => π * τ) (fun τ => π⁻¹ * τ)
  · intro τ hτ; exact mul_mem_Gc hπ hτ
  · intro τ hτ; exact mul_mem_Gc (inv_mem_Gc hπ) hτ
  · intro τ _; simp
  · intro τ _; simp
  · intro τ _; rfl

theorem Xi_herm (c : Fin m → K) : (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ)ᴴ = Xi c := by
  unfold Xi
  rw [conjTranspose_smul, conjTranspose_sum]
  simp only [permM_conjTranspose]
  congr 1
  · simp
  · apply Finset.sum_nbij' (fun τ => τ⁻¹) (fun τ => τ⁻¹)
    · intro τ hτ; exact inv_mem_Gc hτ
    · intro τ hτ; exact inv_mem_Gc hτ
    · intro τ _; simp
    · intro τ _; simp
    · intro τ _; rfl

theorem Xi_idem (c : Fin m → K) :
    (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ) * Xi c = Xi c := by
  unfold Xi
  rw [smul_mul_smul_comm, Finset.sum_mul_sum]
  have h1 : ∑ π ∈ Gc c, ∑ τ ∈ Gc c,
      (permM π : Matrix (Fin m → D) (Fin m → D) ℂ) * permM τ =
      ∑ π ∈ Gc c, ∑ τ ∈ Gc c, (permM τ : Matrix (Fin m → D) (Fin m → D) ℂ) := by
    apply Finset.sum_congr rfl
    intro π hπ
    simp only [permM_mul]
    exact sum_Gc_reindex_mul c hπ (fun τ => permM τ)
  rw [h1, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hG : ((Gc c).card : ℂ) ≠ 0 := by exact_mod_cast (card_Gc_pos c).ne'
  congr 1
  field_simp

theorem Xi_mulVec_fix (c : Fin m → K) (w : (Fin m → D) → ℂ)
    (hw : ∀ π ∈ Gc c, ∀ f, w (f ∘ π) = w f) :
    (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ) *ᵥ w = w := by
  unfold Xi
  rw [smul_mulVec, sum_mulVec]
  funext f
  simp only [Pi.smul_apply, Finset.sum_apply, permM_mulVec, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun π hπ => hw π hπ f), Finset.sum_const, nsmul_eq_mul]
  have hG : ((Gc c).card : ℂ) ≠ 0 := by exact_mod_cast (card_Gc_pos c).ne'
  field_simp

theorem Xi_psd (c : Fin m → K) : (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ)
  rwa [Xi_herm, Xi_idem] at h

/-- domination of a rank-one projector onto an invariant unit vector -/
theorem Xi_sub_proj_psd (c : Fin m → K) (w : (Fin m → D) → ℂ)
    (hw : ∀ π ∈ Gc c, ∀ f, w (f ∘ π) = w f) (hn : star w ⬝ᵥ w = 1) :
    ((Xi c : Matrix (Fin m → D) (Fin m → D) ℂ) - vecMulVec w (star w)).PosSemidef := by
  set P : Matrix (Fin m → D) (Fin m → D) ℂ := 1 - vecMulVec w (star w) with hP
  have hPh : Pᴴ = P := by
    rw [hP, conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]
  have hPP : P * P = P := by
    rw [hP, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, vecMulVec_mul_vecMulVec, hn,
      one_smul]
    abel
  have hX := Xi_herm (D := D) c
  have hXX := Xi_idem (D := D) c
  have hXw := Xi_mulVec_fix (D := D) c w hw
  have h1 : (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ)ᴴ * (Pᴴ * P) * Xi c =
      (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ) - vecMulVec w (star w) := by
    have hvX : star w ᵥ* (Xi c : Matrix (Fin m → D) (Fin m → D) ℂ) = star w := by
      conv_lhs => rw [← hX]
      rw [← star_mulVec, hXw]
    rw [hPh, hPP, hX, hP, mul_sub, sub_mul, mul_one, hXX, mul_vecMulVec, hXw,
      vecMulVec_mul, hvX]
  rw [← h1]
  exact (posSemidef_conjTranspose_mul_self P).conjTranspose_mul_mul_same _

end Xi


/-! ## partial trace, domination, trace bound, commutation -/

section PTr
variable {B : Type} [Fintype B] [DecidableEq B] {m : ℕ}

def zipF (a b : Fin m → B) : Fin m → B × B := fun k => (a k, b k)

def ptr2 (M : Matrix (Fin m → B × B) (Fin m → B × B) ℂ) : Matrix (Fin m → B) (Fin m → B) ℂ :=
  of fun a a' => ∑ b : Fin m → B, M (zipF a b) (zipF a' b)

def insK (b : Fin m → B) : Matrix (Fin m → B × B) (Fin m → B) ℂ :=
  of fun f a => if f = zipF a b then 1 else 0

theorem ptr2_eq_sum (M : Matrix (Fin m → B × B) (Fin m → B × B) ℂ) :
    ptr2 M = ∑ b : Fin m → B, (insK b : Matrix (Fin m → B × B) (Fin m → B) ℂ)ᴴ * M *
      (insK b : Matrix (Fin m → B × B) (Fin m → B) ℂ) := by
  ext a a'
  simp only [ptr2, of_apply, Matrix.sum_apply, mul_apply, conjTranspose_apply, insK]
  apply Finset.sum_congr rfl; intro b _
  simp [Finset.sum_ite_eq']

theorem ptr2_psd {M : Matrix (Fin m → B × B) (Fin m → B × B) ℂ} (hM : M.PosSemidef) :
    (ptr2 M).PosSemidef := by
  rw [ptr2_eq_sum]
  apply Finset.sum_induction _ (fun N : Matrix (Fin m → B) (Fin m → B) ℂ => N.PosSemidef)
  · intro x y hx hy; exact hx.add hy
  · exact PosSemidef.zero
  · intro b _; exact hM.conjTranspose_mul_mul_same _

theorem ptr2_sub (M N : Matrix (Fin m → B × B) (Fin m → B × B) ℂ) :
    ptr2 (M - N) = ptr2 M - ptr2 N := by
  ext a a'; simp [ptr2, Finset.sum_sub_distrib]

theorem ptr2_smul (z : ℂ) (M : Matrix (Fin m → B × B) (Fin m → B × B) ℂ) :
    ptr2 (z • M) = z • ptr2 M := by
  ext a a'; simp [ptr2, Finset.mul_sum]

theorem ptr2_sum {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin m → B × B) (Fin m → B × B) ℂ) :
    ptr2 (∑ i ∈ s, M i) = ∑ i ∈ s, ptr2 (M i) := by
  ext a a'; simp only [ptr2, of_apply, Matrix.sum_apply]; rw [Finset.sum_comm]

theorem trace_ptr2 (M : Matrix (Fin m → B × B) (Fin m → B × B) ℂ) :
    (ptr2 M).trace = M.trace := by
  simp only [trace, diag_apply, ptr2, of_apply]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => B) (fun _ => B)).symm
    _ _ (fun ab => rfl)

theorem ptr2_permM (π : Equiv.Perm (Fin m)) :
    ptr2 (permM (D := B × B) π) = (permM (D := B) π).trace • permM (D := B) π := by
  ext a a'
  simp only [ptr2, permM, of_apply, Matrix.smul_apply, trace, diag_apply, smul_eq_mul]
  have key : ∀ b : Fin m → B, (zipF a' b = zipF a b ∘ π) ↔ (a' = a ∘ π ∧ b = b ∘ π) := by
    intro b; constructor
    · intro h
      constructor
      · funext k; have := congrFun h k; simp only [zipF, Function.comp_apply, Prod.mk.injEq] at this
        exact this.1
      · funext k; have := congrFun h k; simp only [zipF, Function.comp_apply, Prod.mk.injEq] at this
        exact this.2
    · rintro ⟨h1, h2⟩; funext k
      simp only [zipF, Function.comp_apply]
      rw [congrFun h1 k, congrFun h2 k]; rfl
  simp_rw [key]
  by_cases ha : a' = a ∘ π
  · simp [ha]
  · simp [ha]

end PTr

section Dom
variable {K : Type} [Fintype K] [DecidableEq K] {B : Type} [Fintype B] [DecidableEq B] {m : ℕ}

theorem sqrt_mul_sqrt_density (R : Matrix B B ℂ) (hR : R.PosSemidef) :
    cfc Real.sqrt R * (cfc Real.sqrt R)ᴴ = R ∧ (cfc Real.sqrt R).IsHermitian := by
  have hRe := herm_ud hR.1
  have hs : cfc Real.sqrt R = ud hR.1.eigenvectorUnitary (fun i => Real.sqrt (hR.1.eigenvalues i)) :=
    cfc_udiag _ hR.1 _ _ hRe _
  have hh : (cfc Real.sqrt R).IsHermitian := hs ▸ ud_herm _ _
  refine ⟨?_, hh⟩
  rw [hh.eq, hs, ud_mul]
  conv_rhs => rw [hRe]
  congr 1
  funext i
  exact Real.mul_self_sqrt (hR.eigenvalues_nonneg i)

/-- the product purification vector -/
noncomputable def purVec (R : Fin m → Matrix B B ℂ) : (Fin m → B × B) → ℂ :=
  fun f => ∏ k, (cfc Real.sqrt (R k)) (f k).1 (f k).2

theorem ptr2_purVec (R : Fin m → Matrix B B ℂ) (hR : ∀ k, (R k).PosSemidef) :
    ptr2 (vecMulVec (purVec R) (star (purVec R))) = UnivCorrDetect.tensorProd R := by
  ext a a'
  simp only [ptr2, vecMulVec_apply, Pi.star_apply, purVec, zipF, UnivCorrDetect.tensorProd,
    of_apply, star_prod, ← Finset.prod_mul_distrib]
  have hps := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset B))
    (fun k β => cfc Real.sqrt (R k) (a k) β * star (cfc Real.sqrt (R k) (a' k) β))
  rw [Fintype.piFinset_univ] at hps
  rw [← hps]
  apply Finset.prod_congr rfl
  intro k _
  have h := (sqrt_mul_sqrt_density (R k) (hR k)).1
  have := congrFun (congrFun h (a k)) (a' k)
  rw [← this, mul_apply]
  simp [conjTranspose_apply]

theorem purVec_norm (R : Fin m → Matrix B B ℂ) (hR : ∀ k, QAlgorithms.IsDensityMatrix (R k)) :
    star (purVec R) ⬝ᵥ purVec R = 1 := by
  simp only [dotProduct, Pi.star_apply, purVec, star_prod, ← Finset.prod_mul_distrib]
  have hps := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (B × B)))
    (fun k e => star (cfc Real.sqrt (R k) e.1 e.2) * cfc Real.sqrt (R k) e.1 e.2)
  rw [Fintype.piFinset_univ] at hps
  rw [← hps]
  apply Finset.prod_eq_one
  intro k _
  have h := (sqrt_mul_sqrt_density (R k) (hR k).1)
  have htr := (hR k).2
  rw [← h.1] at htr
  rw [← htr, trace, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro α _
  simp only [diag_apply, mul_apply, conjTranspose_apply]
  apply Finset.sum_congr rfl; intro β _
  ring

theorem purVec_inv (c : Fin m → K) (R0 : K → Matrix B B ℂ) :
    ∀ π ∈ Gc c, ∀ f, purVec (fun k => R0 (c k)) (f ∘ π) = purVec (fun k => R0 (c k)) f := by
  intro π hπ f
  rw [mem_Gc] at hπ
  simp only [purVec, Function.comp_apply]
  have h2 : ∀ k, cfc Real.sqrt (R0 (c k)) (f (π k)).1 (f (π k)).2 =
      (fun j => cfc Real.sqrt (R0 (c j)) (f j).1 (f j).2) (π k) := fun k => by
    simp only []; rw [show c (π k) = c k from congrFun hπ k]
  rw [Finset.prod_congr rfl (fun k _ => h2 k)]
  exact Equiv.prod_comp π (fun j => cfc Real.sqrt (R0 (c j)) (f j).1 (f j).2)

/-- domination `ρ^{x} ≤ Tr(Ξ_x) σ^x`, in the form `ptr2 Ξ_c - ⊗ R0(c k) ≥ 0`. -/
theorem domination (c : Fin m → K) (R0 : K → Matrix B B ℂ)
    (hR : ∀ y, QAlgorithms.IsDensityMatrix (R0 y)) :
    (ptr2 (Xi (D := B × B) c) - UnivCorrDetect.tensorProd (fun k => R0 (c k))).PosSemidef := by
  rw [← ptr2_purVec (fun k => R0 (c k)) (fun k => (hR (c k)).1), ← ptr2_sub]
  exact ptr2_psd (Xi_sub_proj_psd c _ (purVec_inv c R0)
    (purVec_norm _ (fun k => hR (c k))))

end Dom


/-! ## counting and commutation -/

section Count
variable {K : Type} [Fintype K] [DecidableEq K] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

/-- joint type count -/
def kap (c : Fin m → K) (f : Fin m → D) : K × D → Fin (m + 1) :=
  fun v => ⟨(Finset.univ.filter (fun i => c i = v.1 ∧ f i = v.2)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

theorem trans_of_kap {c : Fin m → K} {f g : Fin m → D} (h : kap c g = kap c f) :
    ∃ π ∈ Gc c, g = f ∘ π := by
  classical
  let F : Fin m → K × D := fun i => (c i, f i)
  let G' : Fin m → K × D := fun i => (c i, g i)
  have hcard : ∀ v, Fintype.card {i // G' i = v} = Fintype.card {i // F i = v} := by
    intro v
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have := congrArg Fin.val (congrFun h v)
    simp only [kap] at this
    convert this using 2 <;> ext i <;> simp [F, G', Prod.ext_iff]
  let e : ∀ v, {i // G' i = v} ≃ {i // F i = v} := fun v => Fintype.equivOfCardEq (hcard v)
  let π : Equiv.Perm (Fin m) := Equiv.ofFiberEquiv e
  have hπ : ∀ i, F (π i) = G' i := fun i => Equiv.ofFiberEquiv_map e i
  refine ⟨π, ?_, ?_⟩
  · rw [mem_Gc]; funext i; exact congrArg Prod.fst (hπ i)
  · funext i; exact (congrArg Prod.snd (hπ i)).symm

theorem stab_mul_class_le (c : Fin m → K) (f : Fin m → D) :
    ((Gc c).filter (fun σ : Equiv.Perm (Fin m) => f = f ∘ ⇑σ)).card *
      (Finset.univ.filter (fun g => kap c g = kap c f)).card ≤ (Gc c).card := by
  classical
  have hch : ∀ g ∈ Finset.univ.filter (fun g => kap c g = kap c f), ∃ π ∈ Gc c, g = f ∘ π :=
    fun g hg => trans_of_kap (Finset.mem_filter.mp hg).2
  choose! pg hpg using hch
  rw [← Finset.card_product]
  have ex : ∀ z ∈ ((Gc c).filter (fun σ : Equiv.Perm (Fin m) => f = f ∘ ⇑σ)) ×ˢ
      (Finset.univ.filter (fun g => kap c g = kap c f)), f ∘ ⇑(z.1 * pg z.2) = z.2 := by
    intro z hz
    rw [Finset.mem_product] at hz
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ← (Finset.mem_filter.mp hz.1).2,
      ← (hpg z.2 hz.2).2]
  apply Finset.card_le_card_of_injOn (fun x => x.1 * pg x.2)
  · intro x hx
    have hx' := Finset.mem_product.mp hx
    exact mul_mem_Gc (Finset.mem_filter.mp hx'.1).1 (hpg x.2 hx'.2).1
  · intro x hx y hy hxy
    have h2 : x.2 = y.2 := by
      rw [← ex x hx, ← ex y hy]
      simp only at hxy
      rw [hxy]
    have h1 : x.1 = y.1 := by
      simp only at hxy
      rw [h2] at hxy
      exact mul_right_cancel hxy
    exact Prod.ext h1 h2

theorem trace_permM (π : Equiv.Perm (Fin m)) :
    (permM (D := D) π).trace =
      ((Finset.univ.filter (fun f : Fin m → D => f = f ∘ π)).card : ℂ) := by
  simp [trace, permM, Finset.sum_boole]

theorem sum_inv_class_le (c : Fin m → K) :
    ∑ f : Fin m → D, (1 / ((Finset.univ.filter (fun g => kap c g = kap c f)).card : ℝ)) ≤
      ((m : ℝ) + 1) ^ (Fintype.card K * Fintype.card D) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (kap c)]
  calc ∑ v : K × D → Fin (m + 1), ∑ f ∈ Finset.univ.filter (fun f => kap c f = v),
        (1 / ((Finset.univ.filter (fun g => kap c g = kap c f)).card : ℝ))
      ≤ ∑ v : K × D → Fin (m + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        rw [Finset.sum_congr rfl (fun f hf => by rw [(Finset.mem_filter.mp hf).2])]
        rw [Finset.sum_const, nsmul_eq_mul]
        by_cases h0 : (Finset.univ.filter (fun g => kap c g = v)).card = 0
        · rw [h0]; simp
        · rw [mul_one_div, div_self (by exact_mod_cast h0)]
    _ = ((m : ℝ) + 1) ^ (Fintype.card K * Fintype.card D) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_fin]
        simp

theorem trace_Xi (c : Fin m → K) :
    (Xi (D := D) c).trace = ((((∑ π ∈ Gc c,
      (Finset.univ.filter (fun f : Fin m → D => f = f ∘ π)).card : ℕ) : ℝ) /
        (Gc c).card : ℝ) : ℂ) := by
  unfold Xi
  rw [trace_smul, trace_sum]
  simp only [trace_permM, smul_eq_mul]
  push_cast
  ring

theorem trace_Xi_le (c : Fin m → K) :
    (((∑ π ∈ Gc c, (Finset.univ.filter (fun f : Fin m → D => f = f ∘ π)).card : ℕ) : ℝ) /
        (Gc c).card : ℝ) ≤ ((m : ℝ) + 1) ^ (Fintype.card K * Fintype.card D) := by
  classical
  have hG : (0 : ℝ) < (Gc c).card := by exact_mod_cast card_Gc_pos c
  have hswap : (∑ π ∈ Gc c, (Finset.univ.filter (fun f : Fin m → D => f = f ∘ π)).card) =
      ∑ f : Fin m → D, ((Gc c).filter (fun σ : Equiv.Perm (Fin m) => f = f ∘ ⇑σ)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, div_le_iff₀ hG]
  calc ((∑ f : Fin m → D, ((Gc c).filter (fun σ : Equiv.Perm (Fin m) => f = f ∘ ⇑σ)).card : ℕ) : ℝ)
      ≤ ∑ f : Fin m → D, ((Gc c).card : ℝ) *
          (1 / ((Finset.univ.filter (fun g => kap c g = kap c f)).card : ℝ)) := by
        push_cast
        apply Finset.sum_le_sum
        intro f _
        have hpos : (0 : ℝ) < (Finset.univ.filter (fun g => kap c g = kap c f)).card := by
          exact_mod_cast Finset.card_pos.mpr ⟨f, by simp⟩
        rw [mul_one_div, le_div_iff₀ hpos]
        exact_mod_cast stab_mul_class_le c f
    _ = ((Gc c).card : ℝ) * ∑ f : Fin m → D,
          (1 / ((Finset.univ.filter (fun g => kap c g = kap c f)).card : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ ((Gc c).card : ℝ) * ((m : ℝ) + 1) ^ (Fintype.card K * Fintype.card D) := by
        apply mul_le_mul_of_nonneg_left (sum_inv_class_le c) hG.le
    _ = _ := by ring

end Count

section Comm
variable {K : Type} [Fintype K] [DecidableEq K] {B : Type} [Fintype B] [DecidableEq B] {m : ℕ}

theorem ptr2_Xi_eq (c : Fin m → K) :
    ptr2 (Xi (D := B × B) c) = (1 / ((Gc c).card : ℂ)) •
      ∑ π ∈ Gc c, (permM (D := B) π).trace • permM (D := B) π := by
  unfold Xi; rw [ptr2_smul, ptr2_sum]; simp only [ptr2_permM]

theorem commute_ptr2_Xi (c : Fin m → K) (M : Matrix (Fin m → B) (Fin m → B) ℂ)
    (hM : ∀ π ∈ Gc c, Commute M (permM π)) : Commute M (ptr2 (Xi (D := B × B) c)) := by
  rw [ptr2_Xi_eq]
  apply Commute.smul_right
  apply Commute.sum_right
  intro π hπ
  exact (hM π hπ).smul_right _

theorem tensorProd_commute_permM (c : Fin m → K) (R0 : K → Matrix B B ℂ)
    (π : Equiv.Perm (Fin m)) (hπ : π ∈ Gc c) :
    Commute (UnivCorrDetect.tensorProd (fun k => R0 (c k))) (permM π) := by
  rw [mem_Gc] at hπ
  ext f g
  simp only [mul_apply, permM, of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  rw [Finset.sum_eq_single (g ∘ ⇑π⁻¹)]
  · have hg : g = g ∘ ⇑π⁻¹ ∘ ⇑π := by funext i; simp
    rw [if_pos (by rw [← Function.comp_assoc] at hg; exact hg)]
    simp only [Finset.mem_univ, if_true, UnivCorrDetect.tensorProd, of_apply]
    symm
    have h2 : ∀ k, R0 (c k) (f (π k)) (g k) =
        (fun j => R0 (c j) (f j) (g (π⁻¹ j))) (π k) := fun k => by
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      rw [show c (π k) = c k from congrFun hπ k]
    simp only [Function.comp_apply]
    rw [Finset.prod_congr rfl (fun k _ => h2 k)]
    exact Equiv.prod_comp π (fun j => R0 (c j) (f j) (g (π⁻¹ j)))
  · intro h _ hh
    rw [if_neg]
    intro hc
    apply hh
    rw [hc]; funext i; simp
  · simp

theorem permM_commute_ptr2_Xi_const (τ : Equiv.Perm (Fin m)) :
    Commute (permM (D := B) τ) (ptr2 (Xi (D := B × B) (fun _ : Fin m => ()))) := by
  rw [ptr2_Xi_eq]
  apply Commute.smul_right
  set S := ∑ π ∈ Gc (fun _ : Fin m => ()), (permM (D := B) π).trace • permM (D := B) π
  have hall : ∀ π : Equiv.Perm (Fin m), π ∈ Gc (fun _ : Fin m => ()) := fun π => by
    rw [mem_Gc]
  have hconj : permM (D := B) τ * S * permM τ⁻¹ = S := by
    simp only [S, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, permM_mul]
    apply Finset.sum_nbij' (fun π => τ * π * τ⁻¹) (fun π => τ⁻¹ * π * τ)
    · intro π _; exact hall _
    · intro π _; exact hall _
    · intro π _; group
    · intro π _; group
    · intro π _
      rw [trace_permM_conj]
  show permM τ * S = S * permM τ
  calc permM (D := B) τ * S = permM τ * S * (permM τ⁻¹ * permM τ) := by
        rw [permM_mul, inv_mul_cancel, permM_one, mul_one]
    _ = (permM τ * S * permM τ⁻¹) * permM τ := by simp only [mul_assoc]
    _ = S * permM τ := by rw [hconj]

theorem commute_sigma (c : Fin m → K) :
    Commute (ptr2 (Xi (D := B × B) c)) (ptr2 (Xi (D := B × B) (fun _ : Fin m => ()))) := by
  rw [ptr2_Xi_eq]
  apply Commute.smul_left
  apply Commute.sum_left
  intro π _
  exact (permM_commute_ptr2_Xi_const π).smul_left _

end Comm


/-! ## cq block structure -/

section CQ
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

open UnivCorrDetect

/-- block-diagonal matrix on `(X × B)^n` from blocks indexed by `x ∈ X^n` -/
def blk {n : ℕ} (M : (Fin n → X) → Matrix (Fin n → B) (Fin n → B) ℂ) :
    Matrix (Fin n → X × B) (Fin n → X × B) ℂ :=
  of fun i j => if (fun k => (i k).1) = (fun k => (j k).1) then
    M (fun k => (i k).1) (fun k => (i k).2) (fun k => (j k).2) else 0

def eqv (n : ℕ) : (Fin n → X × B) ≃ (Fin n → X) × (Fin n → B) :=
  Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => B)

theorem blk_sub {n : ℕ} (M N : (Fin n → X) → Matrix (Fin n → B) (Fin n → B) ℂ) :
    blk M - blk N = blk (fun x => M x - N x) := by
  ext i j; simp only [blk, of_apply, Matrix.sub_apply]; split_ifs <;> simp

theorem blk_one {n : ℕ} : blk (fun _ : Fin n → X => (1 : Matrix (Fin n → B) (Fin n → B) ℂ)) = 1 := by
  ext i j
  simp only [blk, of_apply, one_apply]
  by_cases h : (fun k => (i k).1) = (fun k => (j k).1)
  · rw [if_pos h]
    by_cases h2 : (fun k => (i k).2) = (fun k => (j k).2)
    · rw [if_pos h2, if_pos]; funext k; exact Prod.ext (congrFun h k) (congrFun h2 k)
    · rw [if_neg h2, if_neg]; intro h3; apply h2; rw [h3]
  · rw [if_neg h, if_neg]; intro h3; apply h; rw [h3]

def blkE {n : ℕ} (x : Fin n → X) : Matrix (Fin n → B) (Fin n → X × B) ℂ :=
  of fun b i => if (fun k => (i k).1) = x ∧ (fun k => (i k).2) = b then 1 else 0

theorem blkE_conj_apply {n : ℕ} (x : Fin n → X) (M : Matrix (Fin n → B) (Fin n → B) ℂ)
    (i j : Fin n → X × B) :
    ((blkE (B := B) x)ᴴ * M * blkE (B := B) x) i j =
      if (fun k => (i k).1) = x ∧ (fun k => (j k).1) = x then
        M (fun k => (i k).2) (fun k => (j k).2) else 0 := by
  have h1 : ∀ b', ((blkE (B := B) x)ᴴ * M) i b' =
      if (fun k => (i k).1) = x then M (fun k => (i k).2) b' else 0 := by
    intro b'
    rw [mul_apply]
    by_cases hx : (fun k => (i k).1) = x
    · rw [if_pos hx, Finset.sum_eq_single (fun k => (i k).2)]
      · simp [blkE, hx, conjTranspose_apply]
      · intro b _ hb; simp [blkE, Ne.symm hb, conjTranspose_apply]
      · simp
    · rw [if_neg hx]; apply Finset.sum_eq_zero; intro b _; simp [blkE, hx, conjTranspose_apply]
  rw [mul_apply]
  simp_rw [h1]
  by_cases hj : (fun k => (j k).1) = x
  · rw [Finset.sum_eq_single (fun k => (j k).2)]
    · by_cases hi : (fun k => (i k).1) = x <;> simp [blkE, hi, hj]
    · intro b _ hb; simp [blkE, Ne.symm hb]
    · simp
  · rw [if_neg (fun h => hj h.2)]; apply Finset.sum_eq_zero; intro b _; simp [blkE, hj]

theorem blk_eq_sum {n : ℕ} (M : (Fin n → X) → Matrix (Fin n → B) (Fin n → B) ℂ) :
    blk M = ∑ x, (blkE (B := B) x : Matrix (Fin n → B) (Fin n → X × B) ℂ)ᴴ * M x *
      blkE (B := B) x := by
  ext i j
  rw [Matrix.sum_apply]
  simp_rw [blkE_conj_apply]
  simp only [blk, of_apply]
  by_cases h : (fun k => (i k).1) = (fun k => (j k).1)
  · rw [if_pos h, Finset.sum_eq_single (fun k => (i k).1)]
    · rw [if_pos ⟨rfl, h.symm⟩]
    · intro x _ hx; rw [if_neg (fun h2 => hx h2.1.symm)]
    · simp
  · rw [if_neg h]; symm; apply Finset.sum_eq_zero; intro x _
    rw [if_neg (fun h2 => h (h2.1.trans h2.2.symm))]

theorem blkE_mul {n : ℕ} (x y : Fin n → X) :
    (blkE (B := B) x : Matrix (Fin n → B) (Fin n → X × B) ℂ) * (blkE (B := B) y)ᴴ =
      if x = y then 1 else 0 := by
  ext b b'
  simp only [blkE, mul_apply, conjTranspose_apply, of_apply]
  rw [Finset.sum_eq_single (fun k => (x k, b k))]
  · by_cases hxy : x = y
    · subst hxy
      by_cases hb : b = b'
      · subst hb; simp
      · simp [hb]
    · simp [hxy]
  · intro i _ hi
    have : ¬ ((fun k => (i k).1) = x ∧ (fun k => (i k).2) = b) := by
      rintro ⟨h1, h2⟩; apply hi; funext k; exact Prod.ext (congrFun h1 k) (congrFun h2 k)
    simp [this]
  · simp

theorem blk_mul {n : ℕ} (M N : (Fin n → X) → Matrix (Fin n → B) (Fin n → B) ℂ) :
    blk M * blk N = blk (fun x => M x * N x) := by
  rw [blk_eq_sum M, blk_eq_sum N, blk_eq_sum (fun x => M x * N x), Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_eq_single x]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (blkE (B := B) x) (blkE (B := B) x)ᴴ, blkE_mul, if_pos rfl,
      Matrix.one_mul]
  · intro y _ hy
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (blkE (B := B) x) (blkE (B := B) y)ᴴ, blkE_mul, if_neg (Ne.symm hy)]
    simp
  · simp

theorem trace_blk {n : ℕ} (M : (Fin n → X) → Matrix (Fin n → B) (Fin n → B) ℂ) :
    (blk M).trace = ∑ x, (M x).trace := by
  rw [blk_eq_sum, trace_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [trace_mul_cycle, blkE_mul, if_pos rfl, one_mul]

theorem blk_psd {n : ℕ} (M : (Fin n → X) → Matrix (Fin n → B) (Fin n → B) ℂ)
    (hM : ∀ x, (M x).PosSemidef) : (blk M).PosSemidef := by
  rw [blk_eq_sum]
  apply Finset.sum_induction _ (fun N : Matrix (Fin n → X × B) (Fin n → X × B) ℂ => N.PosSemidef)
  · intro x y hx hy; exact hx.add hy
  · exact PosSemidef.zero
  · intro x _; exact (hM x).conjTranspose_mul_mul_same _

theorem tensorPow_cqState (p : X → ℝ) (ρs : X → Matrix B B ℂ) (n : ℕ) :
    tensorPow (cqState p ρs) n =
      blk (fun x => ((∏ k, p (x k) : ℝ) : ℂ) • tensorProd (fun k => ρs (x k))) := by
  ext i j
  simp only [tensorPow, cqState, tensorProd, blk, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_ite_zero]
  by_cases h : (fun k => (i k).1) = (fun k => (j k).1)
  · rw [if_pos (fun k _ => congrFun h k), if_pos h, Finset.prod_mul_distrib]; push_cast; rfl
  · rw [if_neg (fun hk => h (funext fun k => hk k (Finset.mem_univ k))), if_neg h]

theorem traceRight_cqState (p : X → ℝ) (ρs : X → Matrix B B ℂ)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) (σ : Matrix B B ℂ) :
    QAlgorithms.traceRight (cqState p ρs) ⊗ₖ σ = cqState p (fun _ => σ) := by
  ext i j
  simp only [QAlgorithms.traceRight, cqState, kroneckerMap_apply, of_apply]
  by_cases h : i.1 = j.1
  · rw [if_pos h, h]
    simp only [if_true]
    have : ∑ x : B, (p j.1 : ℂ) * ρs j.1 x x = p j.1 := by
      rw [← Finset.mul_sum]
      have := (hρ j.1).2
      simp only [trace, diag_apply] at this
      rw [this, mul_one]
    rw [this]
  · rw [if_neg h]; simp [h]

end CQ


section Aux
variable {N : Type} [Fintype N] [DecidableEq N]

theorem cfc_rpow_psd {M : Matrix N N ℂ} (hM : M.PosSemidef) (s : ℝ) :
    (cfc (fun x : ℝ => x ^ s) M).PosSemidef := by
  rw [cfc_udiag _ hM.1 _ _ (herm_ud hM.1)]
  exact ud_psd _ _ (fun i => Real.rpow_nonneg (hM.eigenvalues_nonneg i) _)

theorem herm_trace_real {M : Matrix N N ℂ} (hM : M.IsHermitian) :
    M.trace = ((M.trace.re : ℝ) : ℂ) := by
  conv_lhs => rw [herm_ud hM]
  conv_rhs => rw [herm_ud hM]
  rw [trace_ud]; simp

theorem trace_re_mul_le_of_psd {ρ A B : Matrix N N ℂ} (hρ : ρ.PosSemidef)
    (h : (B - A).PosSemidef) : (ρ * A).trace.re ≤ (ρ * B).trace.re := by
  have := trace_psd_mul_nonneg hρ h
  rw [mul_sub, trace_sub, Complex.sub_re] at this
  linarith

theorem trace_re_mul_le_of_psd' {Q A B : Matrix N N ℂ} (hQ : Q.PosSemidef)
    (h : (B - A).PosSemidef) : (A * Q).trace.re ≤ (B * Q).trace.re := by
  have := trace_psd_mul_nonneg h hQ
  rw [sub_mul, trace_sub, Complex.sub_re] at this
  linarith

/-- the per-block type-I estimate -/
theorem typeI_block (ρ A Bm : Matrix N N ℂ) (hρ : ρ.PosSemidef) (hA : A.IsHermitian)
    (hB : Bm.PosSemidef) (hAB : Commute A Bm) (hρA : Commute ρ A)
    (εA : ℝ) (hεA : 0 < εA) (hApos : (A - (εA : ℂ) • 1).PosSemidef)
    (hdom : (A - ρ).PosSemidef) (c t : ℝ) (hc : 0 < c) (ht0 : 0 < t) (ht1 : t < 1) :
    (ρ * (1 - cfc (fun x : ℝ => if 0 ≤ x then (1:ℝ) else 0) (A - (c : ℂ) • Bm))).trace.re ≤
      c ^ t * (cfc (fun x : ℝ => x ^ (1 - t)) ρ * cfc (fun x : ℝ => x ^ t) Bm).trace.re := by
  obtain ⟨_, _, hJ1, _⟩ := j1 A Bm hA hB hAB εA hεA hApos c t hc ht0
  have h1 := trace_re_mul_le_of_psd hρ hJ1
  rw [mul_smul_comm, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
  have hJ2 := j2 ρ A hρ hA hρA εA hεA hApos 1 one_pos (by simpa using hdom) t ht0 ht1
  have hBt := cfc_rpow_psd hB t
  have h2 := trace_re_mul_le_of_psd' hBt hJ2
  rw [Real.one_rpow, Complex.ofReal_one, one_smul] at h2
  have hct : 0 ≤ c ^ t := Real.rpow_nonneg hc.le t
  calc (ρ * (1 - cfc (fun x : ℝ => if 0 ≤ x then (1:ℝ) else 0) (A - (c : ℂ) • Bm))).trace.re
      ≤ c ^ t * (ρ * (cfc (fun x : ℝ => x ^ (-t)) A * cfc (fun x : ℝ => x ^ t) Bm)).trace.re := by
        convert h1 using 2
    _ ≤ c ^ t * (cfc (fun x : ℝ => x ^ (1 - t)) ρ * cfc (fun x : ℝ => x ^ t) Bm).trace.re := by
        apply mul_le_mul_of_nonneg_left _ hct
        rw [← Matrix.mul_assoc]
        exact h2

end Aux


/-! ## Sibson's optimal state -/

section SB
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect

theorem sum_prod_fst {F : X × B → ℂ} (a : X) (hF : ∀ k : X × B, k.1 ≠ a → F k = 0) :
    ∑ k : X × B, F k = ∑ c : B, F (a, c) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · intro y _ hy; apply Finset.sum_eq_zero; intro c _; exact hF (y, c) hy
  · simp

/-- block unitary -/
noncomputable def cqU (U : X → Matrix.unitaryGroup B ℂ) : Matrix.unitaryGroup (X × B) ℂ :=
  ⟨of fun i j => if i.1 = j.1 then (U i.1 : Matrix B B ℂ) i.2 j.2 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [mul_apply, sum_prod_fst i.1 (fun k hk => by simp [of_apply, Ne.symm hk])]
    simp only [of_apply, Matrix.star_apply, if_true]
    by_cases h : i.1 = j.1
    · have hU := congrFun (congrFun (Unitary.coe_mul_star_self (U j.1)) i.2) j.2
      rw [mul_apply] at hU
      simp only [Unitary.coe_star] at hU
      simp only [h, if_true]
      rw [show (∑ c, (U j.1 : Matrix B B ℂ) i.2 c * star ((U j.1 : Matrix B B ℂ) j.2 c)) =
        ∑ c, (U j.1 : Matrix B B ℂ) i.2 c * (star (U j.1 : Matrix B B ℂ)) c j.2 from rfl, hU,
        one_apply, one_apply]
      by_cases h2 : i.2 = j.2
      · rw [if_pos h2, if_pos (Prod.ext h h2)]
      · rw [if_neg h2, if_neg (fun h3 => h2 (congrArg Prod.snd h3))]
    · rw [one_apply, if_neg (fun h3 => h (congrArg Prod.fst h3))]
      apply Finset.sum_eq_zero; intro c _
      rw [if_neg (Ne.symm h)]; simp⟩

theorem cqU_apply (U : X → Matrix.unitaryGroup B ℂ) (i j : X × B) :
    (cqU U : Matrix (X × B) (X × B) ℂ) i j =
      if i.1 = j.1 then (U i.1 : Matrix B B ℂ) i.2 j.2 else 0 := rfl

theorem cqState_ud (p : X → ℝ) (U : X → Matrix.unitaryGroup B ℂ) (d : X → B → ℝ) :
    cqState p (fun x => ud (U x) (d x)) = ud (cqU U) (fun i => p i.1 * d i.1 i.2) := by
  ext i j
  have lhs : cqState p (fun x => ud (U x) (d x)) i j = if i.1 = j.1 then (p i.1 : ℂ) *
      ∑ c, (U i.1 : Matrix B B ℂ) i.2 c * (d i.1 c : ℂ) * star ((U i.1 : Matrix B B ℂ) j.2 c)
      else 0 := by
    simp only [cqState, of_apply, ud, mul_apply, diagonal_apply, Matrix.star_apply]
    split_ifs with h
    · congr 1
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [hc']
      · simp
    · rfl
  rw [lhs]
  simp only [ud, mul_apply, diagonal_apply, Matrix.star_apply, cqU_apply]
  rw [sum_prod_fst j.1 (fun k hk => by simp [Ne.symm hk])]
  simp only [if_true]
  have inner : ∀ c : B, (∑ k : X × B, (if i.1 = k.1 then (U i.1 : Matrix B B ℂ) i.2 k.2 else 0) *
      (if k = (j.1, c) then ((p k.1 * d k.1 k.2 : ℝ) : ℂ) else 0)) =
      if i.1 = j.1 then (U i.1 : Matrix B B ℂ) i.2 c * ((p j.1 * d j.1 c : ℝ) : ℂ) else 0 := by
    intro c
    rw [Finset.sum_eq_single (j.1, c)]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  simp only [inner]
  split_ifs with h
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    rw [h]; push_cast; ring
  · simp

theorem cfc_cqState_rpow (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρs : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρs x).PosSemidef) (s : ℝ) (hs : 0 < s) :
    cfc (fun z : ℝ => z ^ s) (cqState p ρs) =
      cqState (fun x => p x ^ s) (fun x => cfc (fun z : ℝ => z ^ s) (ρs x)) := by
  have hρe : ρs = fun x => ud (hρ x).1.eigenvectorUnitary (hρ x).1.eigenvalues :=
    funext fun x => herm_ud (hρ x).1
  have hc : (fun x => cfc (fun z : ℝ => z ^ s) (ρs x)) =
      fun x => ud (hρ x).1.eigenvectorUnitary (fun b => (hρ x).1.eigenvalues b ^ s) :=
    funext fun x => cfc_udiag _ (hρ x).1 _ _ (herm_ud (hρ x).1) _
  rw [hc]
  conv_lhs => rw [hρe]
  rw [cqState_ud, cqState_ud]
  rw [cfc_udiag _ (ud_herm _ _) _ _ rfl]
  unfold ud
  congr 3
  funext i
  rw [Real.mul_rpow (hp _) ((hρ i.1).eigenvalues_nonneg _)]

theorem cqState_mul (a b : X → ℝ) (A Bm : X → Matrix B B ℂ) :
    cqState a A * cqState b Bm = cqState (fun x => a x * b x) (fun x => A x * Bm x) := by
  ext i j
  simp only [cqState, mul_apply, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1]
  · simp only [if_true]
    by_cases h : i.1 = j.1
    · simp only [h, if_true, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _
      push_cast; ring
    · simp [h]
  · intro y _ hy; simp [Ne.symm hy]
  · simp

theorem trace_cqState (q : X → ℝ) (M : X → Matrix B B ℂ) :
    (cqState q M).trace = ∑ x, (q x : ℂ) * (M x).trace := by
  simp only [trace, diag_apply, cqState, of_apply, if_true, Fintype.sum_prod_type,
    Finset.mul_sum]

theorem cqState_mulVec (q : X → ℝ) (M : X → Matrix B B ℂ) (v : X × B → ℂ) (i : X × B) :
    (cqState q M *ᵥ v) i = (q i.1 : ℂ) * (M i.1 *ᵥ (fun b => v (i.1, b))) i.2 := by
  simp only [mulVec, dotProduct, cqState, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1]
  · simp only [if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; ring
  · intro y _ hy; simp [Ne.symm hy]
  · simp

theorem ud_mulVec_zero {N : Type} [Fintype N] [DecidableEq N] (U : Matrix.unitaryGroup N ℂ)
    (x : N → ℝ) (w : N → ℂ) :
    ud U x *ᵥ w = 0 ↔ ∀ j, (x j : ℂ) * (star (U : Matrix N N ℂ) *ᵥ w) j = 0 := by
  have key : ud U x *ᵥ w = (U : Matrix N N ℂ) *ᵥ (diagonal (fun i => (x i : ℂ)) *ᵥ
      (star (U : Matrix N N ℂ) *ᵥ w)) := by
    unfold ud; simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [key]
  constructor
  · intro h j
    have h2 := congrArg (fun v => star (U : Matrix N N ℂ) *ᵥ v) h
    rw [mulVec_mulVec, su, one_mulVec, mulVec_zero] at h2
    have := congrFun h2 j
    rwa [mulVec_diagonal] at this
  · intro h
    have : diagonal (fun i => (x i : ℂ)) *ᵥ (star (U : Matrix N N ℂ) *ᵥ w) = 0 := by
      funext j; rw [mulVec_diagonal]; exact h j
    rw [this, mulVec_zero]

/-- support inclusion for the Sibson state -/
theorem supportLE_sibson (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρs : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρs x).PosSemidef) (α : ℝ) (hα : 0 < α)
    (V : Matrix.unitaryGroup B ℂ) (lam s : B → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hS : ∑ y, (p y : ℂ) • cfc (fun z : ℝ => z ^ α) (ρs y) = ud V lam)
    (hs : ∀ j, s j = 0 → lam j = 0) :
    SupportLE (cqState p ρs) (cqState p (fun _ => ud V s)) := by
  intro v hv
  funext i
  rw [cqState_mulVec, Pi.zero_apply]
  by_cases hpx : p i.1 = 0
  · rw [hpx]; simp
  · set w : B → ℂ := fun b => v (i.1, b)
    have hσw : ud V s *ᵥ w = 0 := by
      funext b
      have := congrFun hv (i.1, b)
      rw [cqState_mulVec, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hpx)
    have hSw : ud V lam *ᵥ w = 0 := by
      rw [ud_mulVec_zero] at hσw ⊢
      intro j
      by_cases hsj : s j = 0
      · rw [hs j hsj]; simp
      · have := hσw j
        exact (mul_eq_zero.mp this).elim (fun h => absurd (by exact_mod_cast h) hsj)
          (fun h => by rw [h, mul_zero])
    have hq : star w ⬝ᵥ (ud V lam *ᵥ w) = 0 := by rw [hSw, dotProduct_zero]
    rw [← hS, sum_mulVec, dotProduct_sum] at hq
    have hterm : ∀ y ∈ Finset.univ, 0 ≤ star w ⬝ᵥ (((p y : ℂ) • cfc (fun z : ℝ => z ^ α) (ρs y)) *ᵥ w) := by
      intro y _
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (by exact_mod_cast hp y)
        ((posSemidef_iff_dotProduct_mulVec.mp (cfc_rpow_psd (hρ y) α)).2 w)
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hq i.1 (Finset.mem_univ _)
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hx0
    have hx1 : star w ⬝ᵥ (cfc (fun z : ℝ => z ^ α) (ρs i.1) *ᵥ w) = 0 :=
      (mul_eq_zero.mp hx0).resolve_left (by exact_mod_cast hpx)
    have hx2 := ((cfc_rpow_psd (hρ i.1) α).dotProduct_mulVec_zero_iff w).mp hx1
    have hρe := herm_ud (hρ i.1).1
    rw [cfc_udiag _ (hρ i.1).1 _ _ hρe] at hx2
    have hx3 : ρs i.1 *ᵥ w = 0 := by
      rw [hρe, ud_mulVec_zero]
      have hx2' : ud (hρ i.1).1.eigenvectorUnitary (fun j => (hρ i.1).1.eigenvalues j ^ α) *ᵥ w
          = 0 := hx2
      rw [ud_mulVec_zero] at hx2'
      intro j
      have := hx2' j
      rcases mul_eq_zero.mp this with h | h
      · have h' : (hρ i.1).1.eigenvalues j ^ α = 0 := by exact_mod_cast h
        rw [Real.rpow_eq_zero ((hρ i.1).eigenvalues_nonneg j) hα.ne'] at h'
        rw [h']; simp
      · rw [h, mul_zero]
    rw [hx3]; simp

end SB


/-! ## main assembly -/



section Main
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect

noncomputable def Sx {n : ℕ} (x : Fin n → X) : Matrix (Fin n → B) (Fin n → B) ℂ :=
  ptr2 (Xi (D := B × B) x)

noncomputable def S0 (n : ℕ) : Matrix (Fin n → B) (Fin n → B) ℂ :=
  ptr2 (Xi (D := B × B) (fun _ : Fin n => ()))

noncomputable def testQ (a : ℝ) {n : ℕ} (x : Fin n → X) : Matrix (Fin n → B) (Fin n → B) ℂ :=
  cfc (fun z : ℝ => if 0 ≤ z then (1:ℝ) else 0)
    (Sx (B := B) x - (((2:ℝ) ^ ((n:ℝ) * a) : ℝ) : ℂ) • S0 n)

noncomputable def testP (a : ℝ) (n : ℕ) : Matrix (Fin n → X × B) (Fin n → X × B) ℂ :=
  blk (fun x => testQ (B := B) a x)

theorem Sx_psd {n : ℕ} (x : Fin n → X) : (Sx (B := B) x).PosSemidef := ptr2_psd (Xi_psd x)

theorem S0_psd (n : ℕ) : (S0 (B := B) n).PosSemidef := ptr2_psd (Xi_psd _)

theorem Sx_comm_S0 {n : ℕ} (x : Fin n → X) : Commute (Sx (B := B) x) (S0 n) := commute_sigma x

theorem trace_Sx_le {n : ℕ} (x : Fin n → X) :
    (Sx (B := B) x).trace.re ≤ ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card (B × B)) := by
  unfold Sx
  rw [trace_ptr2, trace_Xi, Complex.ofReal_re]
  exact trace_Xi_le x

theorem trace_S0_le (n : ℕ) :
    (S0 (B := B) n).trace.re ≤ ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card (B × B)) := by
  unfold S0
  rw [trace_ptr2, trace_Xi, Complex.ofReal_re]
  exact trace_Xi_le _

theorem Sx_pos [Nonempty B] {n : ℕ} (x : Fin n → X) :
    (Sx (B := B) x - (((1 / (Fintype.card B : ℝ)) ^ n : ℝ) : ℂ) • 1).PosSemidef := by
  have hd : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  set R0 : X → Matrix B B ℂ := fun _ => ((1 / (Fintype.card B : ℝ) : ℝ) : ℂ) • 1
  have hR : ∀ y, QAlgorithms.IsDensityMatrix (R0 y) := by
    intro y
    refine ⟨?_, ?_⟩
    · exact PosSemidef.one.smul (by exact_mod_cast (by positivity : (0:ℝ) ≤ 1 / (Fintype.card B : ℝ)))
    · simp only [R0, trace_smul, trace_one, smul_eq_mul]
      push_cast
      field_simp
  have h := domination x R0 hR
  have ht : tensorProd (fun k => R0 (x k)) =
      (((1 / (Fintype.card B : ℝ)) ^ n : ℝ) : ℂ) • (1 : Matrix (Fin n → B) (Fin n → B) ℂ) := by
    simp only [R0]
    rw [show (fun k : Fin n => ((1 / (Fintype.card B : ℝ) : ℝ) : ℂ) • (1 : Matrix B B ℂ)) =
      fun k => diagonal (fun _ => ((1 / (Fintype.card B : ℝ) : ℝ) : ℂ)) by
        funext k; rw [← diagonal_one, ← diagonal_smul]; congr 1; funext _; simp]
    rw [tensorProd_diagonal]
    rw [← diagonal_one, ← diagonal_smul]
    congr 1
    funext i
    simp
  rw [ht] at h
  exact h

theorem herm_sub_smul {N : Type} [Fintype N] {A Bm : Matrix N N ℂ} (hA : A.IsHermitian)
    (hB : Bm.IsHermitian) (r : ℝ) : (A - (r : ℂ) • Bm).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_sub, conjTranspose_smul, hA.eq, hB.eq]
  simp [Complex.star_def, Complex.conj_ofReal]

theorem testQ_psd (a : ℝ) {n : ℕ} (x : Fin n → X) :
    (testQ (B := B) a x).PosSemidef ∧ (1 - testQ (B := B) a x).PosSemidef := by
  unfold testQ
  have hA : (Sx (B := B) x - (((2:ℝ) ^ ((n:ℝ) * a) : ℝ) : ℂ) • S0 n).IsHermitian :=
    herm_sub_smul (Sx_psd x).1 (S0_psd n).1 _
  rw [cfc_udiag _ hA _ _ (herm_ud hA)]
  constructor
  · exact ud_psd _ _ (fun i => by split_ifs <;> norm_num)
  · rw [← ud_one hA.eigenvectorUnitary]
    show (ud _ (fun _ => 1) - ud hA.eigenvectorUnitary
      (fun i => if 0 ≤ hA.eigenvalues i then (1:ℝ) else 0)).PosSemidef
    rw [ud_sub]
    exact ud_psd _ _ (fun i => by split_ifs <;> norm_num)

theorem testP_isTest (a : ℝ) (n : ℕ) : IsTest (testP (X := X) (B := B) a n) := by
  unfold testP
  refine ⟨blk_psd _ (fun x => (testQ_psd a x).1), ?_⟩
  rw [← blk_one, blk_sub]
  exact blk_psd _ (fun x => (testQ_psd a x).2)

theorem sum_iidProb (p : X → ℝ) (hp : IsProbVec p) (n : ℕ) :
    ∑ x : Fin n → X, ∏ k, p (x k) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset X)) (fun _ y => p y)
  rw [Fintype.piFinset_univ] at h
  rw [← h, hp.2]; simp

theorem traceLeft_cqState (p : X → ℝ) (ρs : X → Matrix B B ℂ) :
    QAlgorithms.traceLeft (cqState p ρs) = ∑ x, (p x : ℂ) • ρs x := by
  ext b b'
  simp [QAlgorithms.traceLeft, cqState, Matrix.sum_apply]

theorem rhoB_density (p : X → ℝ) (ρs : X → Matrix B B ℂ) (hp : IsProbVec p)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) :
    QAlgorithms.IsDensityMatrix (QAlgorithms.traceLeft (cqState p ρs)) := by
  rw [traceLeft_cqState]
  refine ⟨?_, ?_⟩
  · apply Finset.sum_induction _ (fun N : Matrix B B ℂ => N.PosSemidef)
    · intro x y hx hy; exact hx.add hy
    · exact PosSemidef.zero
    · intro x _; exact (hρ x).1.smul (by exact_mod_cast hp.1 x)
  · rw [trace_sum]
    simp only [trace_smul, smul_eq_mul, (hρ _).2, mul_one]
    exact_mod_cast hp.2

theorem nonempty_of_density (p : X → ℝ) (ρs : X → Matrix B B ℂ) (hp : IsProbVec p)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) : Nonempty B := by
  by_contra hB
  rw [not_nonempty_iff] at hB
  have hX : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    have := hp.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨x⟩ := hX
  have := (hρ x).2
  rw [trace, Finset.univ_eq_empty, Finset.sum_empty] at this
  exact zero_ne_one this

theorem typeII (a : ℝ) (p : X → ℝ) (ρs : X → Matrix B B ℂ) (hp : IsProbVec p)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) (n : ℕ) :
    (tensorPow (QAlgorithms.traceRight (cqState p ρs) ⊗ₖ
        QAlgorithms.traceLeft (cqState p ρs)) n * testP (X := X) (B := B) a n).trace.re ≤
      ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card (B × B)) * (2 : ℝ) ^ (-((n : ℝ) * a)) := by
  haveI := nonempty_of_density p ρs hp hρ
  set ρB := QAlgorithms.traceLeft (cqState p ρs) with hρBdef
  have hρB : QAlgorithms.IsDensityMatrix ρB := rhoB_density p ρs hp hρ
  rw [traceRight_cqState p ρs hρ, tensorPow_cqState, testP, blk_mul, trace_blk, Complex.re_sum]
  set c := (2:ℝ) ^ ((n:ℝ) * a) with hcdef
  have hc : 0 < c := by positivity
  set M := ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card (B × B))
  have hd : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hε : (0 : ℝ) < (1 / (Fintype.card B : ℝ)) ^ n := by positivity
  have hx : ∀ x : Fin n → X, ((((∏ k, p (x k) : ℝ) : ℂ) • tensorProd (fun _ : Fin n => ρB)) *
      testQ (B := B) a x).trace.re ≤ (∏ k, p (x k)) * (c⁻¹ * M) := by
    intro x
    rw [smul_mul_assoc, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun k _ => hp.1 _))
    have hdom0 : (S0 (B := B) n - tensorProd (fun _ : Fin n => ρB)).PosSemidef :=
      domination (fun _ : Fin n => ()) (fun _ => ρB) (fun _ => hρB)
    have h1 := trace_re_mul_le_of_psd' (testQ_psd a x).1 hdom0
    obtain ⟨_, _, _, h2⟩ := j1 (Sx (B := B) x) (S0 n) (Sx_psd x).1 (S0_psd n) (Sx_comm_S0 x)
      _ hε (Sx_pos x) c 1 hc one_pos
    calc (tensorProd (fun _ : Fin n => ρB) * testQ (B := B) a x).trace.re
        ≤ (S0 (B := B) n * testQ (B := B) a x).trace.re := h1
      _ ≤ c⁻¹ * (Sx (B := B) x).trace.re := h2
      _ ≤ c⁻¹ * M := mul_le_mul_of_nonneg_left (trace_Sx_le x) (inv_nonneg.mpr hc.le)
  calc ∑ x : Fin n → X, ((((∏ k, p (x k) : ℝ) : ℂ) • tensorProd (fun _ : Fin n => ρB)) *
        testQ (B := B) a x).trace.re
      ≤ ∑ x : Fin n → X, (∏ k, p (x k)) * (c⁻¹ * M) := Finset.sum_le_sum (fun x _ => hx x)
    _ = c⁻¹ * M := by rw [← Finset.sum_mul, sum_iidProb p hp n, one_mul]
    _ = M * (2 : ℝ) ^ (-((n : ℝ) * a)) := by rw [Real.rpow_neg (by norm_num), hcdef]; ring

theorem sibson (p : X → ℝ) (ρs : X → Matrix B B ℂ) (hp : IsProbVec p)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (y : ℝ)
    (hy : (y : EReal) ≤ petzRenyiMI (1 - t) (cqState p ρs)) :
    ((cfc (fun z : ℝ => z ^ (1 / (1 - t)))
      (∑ x, (p x : ℂ) • cfc (fun z : ℝ => z ^ (1 - t)) (ρs x))).trace.re) ^ (1 - t) ≤
      (2:ℝ) ^ (-(t * y)) := by
  set α := 1 - t with hαdef
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith
  set S := ∑ x, (p x : ℂ) • cfc (fun z : ℝ => z ^ α) (ρs x) with hSdef
  have hSpsd : S.PosSemidef := by
    apply Finset.sum_induction _ (fun N : Matrix B B ℂ => N.PosSemidef)
    · intro x y hx hy; exact hx.add hy
    · exact PosSemidef.zero
    · intro x _; exact (cfc_rpow_psd (hρ x).1 _).smul (by exact_mod_cast hp.1 x)
  set V := hSpsd.1.eigenvectorUnitary
  set lam := hSpsd.1.eigenvalues
  have hSe : S = ud V lam := herm_ud hSpsd.1
  have hlam : ∀ j, 0 ≤ lam j := hSpsd.eigenvalues_nonneg
  have hR : cfc (fun z : ℝ => z ^ (1 / α)) S = ud V (fun j => lam j ^ (1 / α)) :=
    cfc_udiag _ hSpsd.1 V _ hSe _
  set T := ∑ j, lam j ^ (1 / α) with hTdef
  have hTr : (cfc (fun z : ℝ => z ^ (1 / α)) S).trace.re = T := by
    rw [hR, trace_ud, Complex.re_sum]; simp [hTdef]
  rw [hTr]
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (hlam j) _)
  rcases hT0.eq_or_lt with hT | hT
  · rw [← hT, Real.zero_rpow hα0.ne']; positivity
  set s : B → ℝ := fun j => lam j ^ (1 / α) / T with hsdef
  set σs := ud V s with hσsdef
  have hs0 : ∀ j, 0 ≤ s j := fun j => div_nonneg (Real.rpow_nonneg (hlam j) _) hT.le
  have hσpsd : σs.PosSemidef := ud_psd V s hs0
  have hσ : QAlgorithms.IsDensityMatrix σs := by
    refine ⟨hσpsd, ?_⟩
    rw [hσsdef, trace_ud]
    simp only [hsdef]
    rw [← Complex.ofReal_sum, ← Finset.sum_div, ← hTdef, div_self hT.ne']
    simp
  have hs : ∀ j, s j = 0 → lam j = 0 := by
    intro j hj
    simp only [hsdef] at hj
    rcases div_eq_zero_iff.mp hj with h | h
    · exact (Real.rpow_eq_zero (hlam j) (by positivity)).mp h
    · exact absurd h hT.ne'
  have hsupp := supportLE_sibson p hp.1 ρs (fun x => (hρ x).1) α hα0 V lam s hlam
    (by rw [← hSdef]; exact hSe) hs
  have hreal : ∀ l : ℝ, 0 ≤ l → l * (l ^ (1 / α) / T) ^ (1 - α) = l ^ (1 / α) / T ^ (1 - α) := by
    intro l hl
    rcases hl.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity)]; simp
    · rw [Real.div_rpow (Real.rpow_nonneg hl _) hT.le, ← Real.rpow_mul hl, mul_div_assoc']
      congr 1
      have h1 : (1:ℝ) + 1 / α * (1 - α) = 1 / α := by field_simp; ring
      rw [show l ^ (1 / α) = l ^ ((1:ℝ) + 1 / α * (1 - α)) by rw [h1],
        Real.rpow_add hpos, Real.rpow_one]
  have hval : (cfc (fun z : ℝ => z ^ α) (cqState p ρs) *
      cfc (fun z : ℝ => z ^ (1 - α)) (QAlgorithms.traceRight (cqState p ρs) ⊗ₖ σs)).trace.re =
      T ^ α := by
    rw [traceRight_cqState p ρs hρ, cfc_cqState_rpow p hp.1 ρs (fun x => (hρ x).1) α hα0,
      cfc_cqState_rpow p hp.1 (fun _ => σs) (fun _ => hσpsd) (1 - α) (by linarith),
      cqState_mul, trace_cqState]
    have hpp : ∀ x, p x ^ α * p x ^ (1 - α) = p x := by
      intro x
      rw [← Real.rpow_add' (hp.1 x) (by ring_nf; norm_num)]
      simp
    simp only [hpp]
    have hlin : ∑ x, (p x : ℂ) * (cfc (fun z : ℝ => z ^ α) (ρs x) *
        cfc (fun z : ℝ => z ^ (1 - α)) σs).trace =
        (S * cfc (fun z : ℝ => z ^ (1 - α)) σs).trace := by
      rw [hSdef, Finset.sum_mul, trace_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [smul_mul_assoc, trace_smul, smul_eq_mul]
    rw [hlin, hSe, cfc_udiag _ (ud_herm V s) V s rfl, show (V : Matrix B B ℂ) *
        diagonal (fun i => ((s i ^ (1 - α) : ℝ) : ℂ)) * star (V : Matrix B B ℂ) =
        ud V (fun i => s i ^ (1 - α)) from rfl, ud_mul, trace_ud, Complex.re_sum]
    simp only [Complex.ofReal_re, hsdef]
    rw [Finset.sum_congr rfl (fun j _ => hreal (lam j) (hlam j)), ← Finset.sum_div, ← hTdef]
    rw [Real.rpow_sub hT, Real.rpow_one, div_div_eq_mul_div, mul_div_cancel_left₀ _ hT.ne']
  have hle : petzRenyiMI α (cqState p ρs) ≤
      petzRenyi α (cqState p ρs) (QAlgorithms.traceRight (cqState p ρs) ⊗ₖ σs) := by
    unfold petzRenyiMI
    exact iInf_le (fun σ : {σ : Matrix B B ℂ // QAlgorithms.IsDensityMatrix σ} =>
      petzRenyi α (cqState p ρs) (QAlgorithms.traceRight (cqState p ρs) ⊗ₖ σ.1)) ⟨σs, hσ⟩
  have heq : petzRenyi α (cqState p ρs) (QAlgorithms.traceRight (cqState p ρs) ⊗ₖ σs) =
      (((1 / (α - 1)) * Real.logb 2 (T ^ α) : ℝ) : EReal) := by
    unfold petzRenyi
    rw [if_pos (Or.inl ⟨hα0, hα1, Or.inl (by rw [traceRight_cqState p ρs hρ]; exact hsupp)⟩),
      hval]
  have hy2 : y ≤ (1 / (α - 1)) * Real.logb 2 (T ^ α) := by
    have := hy.trans (hle.trans_eq heq)
    exact_mod_cast this
  have hTα : 0 < T ^ α := Real.rpow_pos_of_pos hT α
  have hlog : Real.logb 2 (T ^ α) ≤ -(t * y) := by
    have hα1' : α - 1 = -t := by rw [hαdef]; ring
    rw [hα1'] at hy2
    have h3 := mul_le_mul_of_nonneg_left hy2 ht0.le
    rw [show t * (1 / -t * Real.logb 2 (T ^ α)) = - Real.logb 2 (T ^ α) by
      field_simp] at h3
    linarith
  exact (Real.logb_le_iff_le_rpow (by norm_num) hTα).mp hlog

theorem typeI (a : ℝ) (p : X → ℝ) (ρs : X → Matrix B B ℂ) (hp : IsProbVec p)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ)
    (y : ℝ) (hy : (y : EReal) ≤ petzRenyiMI (1 - t) (cqState p ρs)) :
    (tensorPow (cqState p ρs) n * (1 - testP (X := X) (B := B) a n)).trace.re ≤
      ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card (B × B)) *
        (2 : ℝ) ^ ((n : ℝ) * t * (a - y)) := by
  haveI := nonempty_of_density p ρs hp hρ
  rw [tensorPow_cqState, testP, ← blk_one, blk_sub, blk_mul, trace_blk, Complex.re_sum]
  set c := (2:ℝ) ^ ((n:ℝ) * a) with hcdef
  have hc : 0 < c := by positivity
  have hd : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hε : (0 : ℝ) < (1 / (Fintype.card B : ℝ)) ^ n := by positivity
  set M0 := ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card (B × B)) with hM0
  -- per-block
  have hx : ∀ x : Fin n → X, ((((∏ k, p (x k) : ℝ) : ℂ) • tensorProd (fun k => ρs (x k))) *
      (1 - testQ (B := B) a x)).trace.re ≤ (∏ k, p (x k)) * (c ^ t *
        (cfc (fun z : ℝ => z ^ (1 - t)) (tensorProd (fun k => ρs (x k))) *
          cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re) := by
    intro x
    rw [smul_mul_assoc, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun k _ => hp.1 _))
    have hρx : (tensorProd (fun k => ρs (x k))).PosSemidef :=
      tensorProd_psd _ (fun k => (hρ (x k)).1)
    have hcomm : Commute (tensorProd (fun k => ρs (x k))) (Sx (B := B) x) :=
      commute_ptr2_Xi x _ (fun π hπ => tensorProd_commute_permM x ρs π hπ)
    exact typeI_block _ _ _ hρx (Sx_psd x).1 (S0_psd n) (Sx_comm_S0 x) hcomm _ hε (Sx_pos x)
      (domination x ρs hρ) c t hc ht0 ht1
  -- the sum
  set S := ∑ y, (p y : ℂ) • cfc (fun z : ℝ => z ^ (1 - t)) (ρs y) with hSdef
  have hSpsd : S.PosSemidef := by
    apply Finset.sum_induction _ (fun N : Matrix B B ℂ => N.PosSemidef)
    · intro x y hx hy; exact hx.add hy
    · exact PosSemidef.zero
    · intro x _; exact (cfc_rpow_psd (hρ x).1 _).smul (by exact_mod_cast hp.1 x)
  have hsum : ∑ x : Fin n → X, (∏ k, p (x k)) *
      (cfc (fun z : ℝ => z ^ (1 - t)) (tensorProd (fun k => ρs (x k))) *
        cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re =
      (tensorPow S n * cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re := by
    rw [← sum_tensorProd, Finset.sum_mul, trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [cfc_tensorProd_rpow _ (fun k => (hρ (x k)).1), smul_mul_assoc, trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
  have hHol := holder_trace (tensorPow S n) (S0 (B := B) n)
    (tensorProd_psd (fun _ : Fin n => S) (fun _ => hSpsd)) (S0_psd n) t ht0 ht1
  have hpow : cfc (fun z : ℝ => z ^ (1 / (1 - t))) (tensorPow S n) =
      tensorPow (cfc (fun z : ℝ => z ^ (1 / (1 - t))) S) n :=
    cfc_tensorProd_rpow (fun _ : Fin n => S) (fun _ => hSpsd) _
  have hS' := cfc_rpow_psd hSpsd (1 / (1 - t))
  set T := (cfc (fun z : ℝ => z ^ (1 / (1 - t))) S).trace.re with hT
  have hT0 : 0 ≤ T := by
    have h := hS'.trace_nonneg.1
    rw [Complex.zero_re] at h
    exact h
  have htrpow : (cfc (fun z : ℝ => z ^ (1 / (1 - t))) (tensorPow S n)).trace.re = T ^ n := by
    rw [hpow]
    show (tensorProd (fun _ : Fin n => cfc (fun z : ℝ => z ^ (1 / (1 - t))) S)).trace.re = T ^ n
    rw [trace_tensorProd, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      herm_trace_real hS'.1, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsib := sibson p ρs hp hρ t ht0 ht1 y hy
  have hS0tr := trace_S0_le (B := B) n
  have hS0nn : 0 ≤ (S0 (B := B) n).trace.re := by
    have h := (S0_psd (B := B) n).trace_nonneg.1
    rw [Complex.zero_re] at h
    exact h
  have hM01 : 1 ≤ M0 := by
    rw [hM0]; apply one_le_pow₀; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hS0t : (S0 (B := B) n).trace.re ^ t ≤ M0 := by
    calc (S0 (B := B) n).trace.re ^ t ≤ M0 ^ t := Real.rpow_le_rpow hS0nn hS0tr ht0.le
      _ ≤ M0 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM01 ht1.le
      _ = M0 := Real.rpow_one M0
  have hTn : (T ^ n) ^ (1 - t) = (T ^ (1 - t)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0, mul_comm, Real.rpow_mul hT0, Real.rpow_natCast]
  have h2y : 0 ≤ (2:ℝ) ^ (-(t * y)) := by positivity
  have hTt : 0 ≤ T ^ (1 - t) := Real.rpow_nonneg hT0 _
  have hct : 0 ≤ c ^ t := Real.rpow_nonneg hc.le t
  calc ∑ x : Fin n → X, ((((∏ k, p (x k) : ℝ) : ℂ) • tensorProd (fun k => ρs (x k))) *
        (1 - testQ (B := B) a x)).trace.re
      ≤ ∑ x : Fin n → X, (∏ k, p (x k)) * (c ^ t *
        (cfc (fun z : ℝ => z ^ (1 - t)) (tensorProd (fun k => ρs (x k))) *
          cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re) :=
        Finset.sum_le_sum (fun x _ => hx x)
    _ = c ^ t * (tensorPow S n * cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re := by
        rw [← hsum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; ring
    _ ≤ c ^ t * ((T ^ n) ^ (1 - t) * (S0 (B := B) n).trace.re ^ t) := by
        apply mul_le_mul_of_nonneg_left _ hct
        rw [← htrpow]; exact hHol
    _ ≤ c ^ t * (((2:ℝ) ^ (-(t * y))) ^ n * M0) := by
        apply mul_le_mul_of_nonneg_left _ hct
        rw [hTn]
        apply mul_le_mul (pow_le_pow_left₀ hTt hsib n) hS0t (Real.rpow_nonneg hS0nn _)
          (pow_nonneg h2y n)
    _ = M0 * (2 : ℝ) ^ ((n : ℝ) * t * (a - y)) := by
        rw [hcdef, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        rw [mul_comm M0, ← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 2
        ring

end Main


/-! ## Theorem 10: Rényi limit -/

section Limit
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect

theorem rpow_inv_hasDerivAt (l : ℝ) (hl : 0 ≤ l) :
    HasDerivAt (fun β : ℝ => l ^ (1 / β)) (-(l * Real.log l)) 1 := by
  rcases hl.eq_or_lt with h0 | hpos
  · rw [← h0]
    have hev : (fun β : ℝ => (0:ℝ) ^ (1 / β)) =ᶠ[nhds 1] fun _ => 0 := by
      filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)] with β hβ
      exact Real.zero_rpow (by simpa using hβ)
    simp only [zero_mul, neg_zero]
    exact (hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq hev
  · have hinv : HasDerivAt (fun β : ℝ => 1 / β) (-1) 1 := by
      have := hasDerivAt_inv (one_ne_zero : (1:ℝ) ≠ 0)
      simpa [one_div] using this
    have := hinv.const_rpow hpos
    convert this using 1
    simp; ring

theorem ud_entry {N : Type} [Fintype N] [DecidableEq N] (U : Matrix.unitaryGroup N ℂ) (x : N → ℝ)
    (i j : N) : ud U x i j = ∑ k, (U : Matrix N N ℂ) i k * (x k : ℂ) * star ((U : Matrix N N ℂ) j k) := by
  simp only [ud, mul_apply, diagonal_apply, Matrix.star_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem ud_continuousAt {N : Type} [Fintype N] [DecidableEq N] (U : Matrix.unitaryGroup N ℂ)
    (f : ℝ → N → ℝ) (hf : ∀ k, ContinuousAt (fun β => f β k) 1) :
    ContinuousAt (fun β => ud U (f β)) 1 := by
  apply continuousAt_pi.mpr; intro i
  apply continuousAt_pi.mpr; intro j
  simp only [ud_entry]
  exact tendsto_finsetSum _ (fun k _ =>
    (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (hf k))).mul
      continuousAt_const)

/-- `H β = Σ_x p_x ρ_x^{1/β}` -/
noncomputable def Hfam (p : X → ℝ) (W : X → Matrix B B ℂ) (β : ℝ) : Matrix B B ℂ :=
  ∑ x, (p x : ℂ) • cfc (fun z : ℝ => z ^ (1 / β)) (W x)

theorem Hfam_psd (p : X → ℝ) (hp : IsProbVec p) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) (β : ℝ) : (Hfam p W β).PosSemidef := by
  apply Finset.sum_induction _ (fun N : Matrix B B ℂ => N.PosSemidef)
  · intro x y hx hy; exact hx.add hy
  · exact PosSemidef.zero
  · intro x _; exact (cfc_rpow_psd (hW x).1 _).smul (by exact_mod_cast hp.1 x)

theorem Hfam_ud (p : X → ℝ) (W : X → Matrix B B ℂ) (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x))
    (β : ℝ) : Hfam p W β = ∑ x, (p x : ℂ) •
      ud (hW x).1.1.eigenvectorUnitary (fun k => (hW x).1.1.eigenvalues k ^ (1 / β)) := by
  unfold Hfam
  apply Finset.sum_congr rfl; intro x _
  rw [cfc_udiag _ (hW x).1.1 _ _ (herm_ud (hW x).1.1)]
  rfl

theorem Hfam_continuousAt (p : X → ℝ) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) : ContinuousAt (Hfam p W) 1 := by
  have : Hfam p W = fun β => ∑ x, (p x : ℂ) •
      ud (hW x).1.1.eigenvectorUnitary (fun k => (hW x).1.1.eigenvalues k ^ (1 / β)) :=
    funext (Hfam_ud p W hW)
  rw [this]
  exact tendsto_finsetSum _ (fun x _ => Filter.Tendsto.const_smul (ud_continuousAt _ _
    (fun k => (rpow_inv_hasDerivAt _ ((hW x).1.eigenvalues_nonneg k)).continuousAt)) _)

theorem Hfam_trace_hasDerivAt (p : X → ℝ) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) :
    HasDerivAt (fun β => (Hfam p W β).trace.re)
      (∑ x, p x * ∑ k, -((hW x).1.1.eigenvalues k * Real.log ((hW x).1.1.eigenvalues k))) 1 := by
  have : (fun β => (Hfam p W β).trace.re) = fun β => ∑ x, p x *
      ∑ k, (hW x).1.1.eigenvalues k ^ (1 / β) := by
    funext β
    rw [Hfam_ud p W hW, trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [trace_smul, trace_ud, smul_eq_mul, ← Complex.ofReal_sum, Complex.re_ofReal_mul]
    simp
  rw [this]
  apply HasDerivAt.fun_sum
  intro x _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro k _
  exact rpow_inv_hasDerivAt _ ((hW x).1.eigenvalues_nonneg k)

end Limit


section Limit2
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect

theorem trace_cfc_ud {N : Type} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ}
    (hM : M.IsHermitian) (U : Matrix.unitaryGroup N ℂ) (d : N → ℝ) (hMe : M = ud U d)
    (f : ℝ → ℝ) : (cfc f M).trace.re = ∑ k, f (d k) := by
  rw [cfc_udiag _ hM U d hMe f]
  rw [show (U : Matrix N N ℂ) * diagonal (fun i => ((f (d i) : ℝ) : ℂ)) * star (U : Matrix N N ℂ)
    = ud U (fun i => f (d i)) from rfl, trace_ud, Complex.re_sum]
  simp

theorem xlogb_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b * Real.logb 2 (a * b) = b * (a * Real.logb 2 a) + a * (b * Real.logb 2 b) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]; simp
  rcases hb.eq_or_lt with h' | h'
  · rw [← h']; simp
  rw [Real.logb_mul h.ne' h'.ne']; ring

theorem vnEntropy_cq (p : X → ℝ) (hp : IsProbVec p) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) :
    QAlgorithms.vnEntropy (cqState p W) =
      -(∑ x, p x * Real.logb 2 (p x)) + ∑ x, p x * QAlgorithms.vnEntropy (W x) := by
  have hWe : W = fun x => ud (hW x).1.1.eigenvectorUnitary (hW x).1.1.eigenvalues :=
    funext fun x => herm_ud (hW x).1.1
  have hcq := cqState_ud p (fun x => (hW x).1.1.eigenvectorUnitary)
    (fun x => (hW x).1.1.eigenvalues)
  rw [← hWe] at hcq
  unfold QAlgorithms.vnEntropy
  rw [trace_cfc_ud (hcq ▸ ud_herm _ _) _ _ hcq]
  have hent : ∀ x, (cfc (fun z : ℝ => z * Real.logb 2 z) (W x)).trace.re =
      ∑ k, (hW x).1.1.eigenvalues k * Real.logb 2 ((hW x).1.1.eigenvalues k) :=
    fun x => trace_cfc_ud (hW x).1.1 _ _ (herm_ud (hW x).1.1) _
  simp only [hent]
  have hsum1 : ∀ x, ∑ k, (hW x).1.1.eigenvalues k = 1 := by
    intro x
    have h1 : (ud (hW x).1.1.eigenvectorUnitary (hW x).1.1.eigenvalues).trace = 1 := by
      rw [← herm_ud (hW x).1.1]; exact (hW x).2
    rw [trace_ud] at h1
    have h2 := congrArg Complex.re h1
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h2
    exact h2
  rw [Fintype.sum_prod_type]
  simp only [xlogb_mul _ _ (hp.1 _) ((hW _).1.eigenvalues_nonneg _), Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hsum1, one_mul]
  simp only [Finset.mul_sum]
  ring_nf
  simp only [Finset.mul_sum, mul_assoc]
  rw [Finset.sum_neg_distrib]
  ring

theorem traceRight_cq (p : X → ℝ) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) :
    QAlgorithms.traceRight (cqState p W) = diagonal (fun x => (p x : ℂ)) := by
  ext i j
  simp only [QAlgorithms.traceRight, cqState, of_apply, diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [if_true]
    rw [← Finset.mul_sum]
    have := (hW i).2
    simp only [trace, diag_apply] at this
    rw [this, mul_one]
  · simp [h]

theorem vnEntropy_diag (p : X → ℝ) :
    QAlgorithms.vnEntropy (diagonal (fun x => (p x : ℂ))) = -(∑ x, p x * Real.logb 2 (p x)) := by
  have h1 : diagonal (fun x => (p x : ℂ)) = ud 1 p := by unfold ud; simp
  unfold QAlgorithms.vnEntropy
  rw [trace_cfc_ud (h1 ▸ ud_herm _ _) 1 p h1]

theorem mutualInfo_cq (p : X → ℝ) (hp : IsProbVec p) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) :
    DattaDiscord.mutualInfo (cqState p W) =
      QAlgorithms.vnEntropy (∑ x, (p x : ℂ) • W x) - ∑ x, p x * QAlgorithms.vnEntropy (W x) := by
  unfold DattaDiscord.mutualInfo
  rw [traceRight_cq p W hW, vnEntropy_diag, traceLeft_cqState, vnEntropy_cq p hp W hW]
  ring

end Limit2


section Limit3
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect Filter Topology

theorem log_trace_cfc (M : Matrix B B ℂ) (hM : M.IsHermitian) :
    (cfc (fun z : ℝ => z * Real.log z) M).trace.re = -(Real.log 2 * QAlgorithms.vnEntropy M) := by
  unfold QAlgorithms.vnEntropy
  rw [trace_cfc_ud hM _ _ (herm_ud hM), trace_cfc_ud hM _ _ (herm_ud hM), mul_neg, neg_neg,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [Real.logb]
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

theorem renyi_limit (p : X → ℝ) (hp : IsProbVec p) (W : X → Matrix B B ℂ)
    (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x)) (y : ℝ)
    (hy : y < DattaDiscord.mutualInfo (cqState p W)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (1 - t) * Real.logb 2 ((cfc (fun z : ℝ => z ^ (1 / (1 - t)))
        (∑ x, (p x : ℂ) • cfc (fun z : ℝ => z ^ (1 - t)) (W x))).trace.re) < -(t * y) := by
  haveI := nonempty_of_density p W hp hW
  set I := DattaDiscord.mutualInfo (cqState p W) with hIdef
  set d := ∑ x, p x * ∑ k, -((hW x).1.1.eigenvalues k * Real.log ((hW x).1.1.eigenvalues k))
    with hddef
  have hG := Matrix.hasDerivAt_trace_rpow_at_one (Hfam p W) (Hfam_continuousAt p W hW)
    (Hfam_psd p hp W hW) d (Hfam_trace_hasDerivAt p W hW)
  set ρB := ∑ x, (p x : ℂ) • W x with hρBdef
  have hρB : QAlgorithms.IsDensityMatrix ρB := by
    have := rhoB_density p W hp hW
    rwa [traceLeft_cqState] at this
  have hH1 : Hfam p W 1 = ρB := by
    unfold Hfam
    apply Finset.sum_congr rfl; intro x _
    congr 1
    rw [show (fun z : ℝ => z ^ (1 / (1:ℝ))) = id by funext z; simp]
    exact cfc_id ℝ (W x) (hW x).1.1
  have hG1 : (cfc (fun z : ℝ => z ^ (1:ℝ)) (Hfam p W 1)).trace.re = 1 := by
    rw [hH1, show (fun z : ℝ => z ^ (1:ℝ)) = id by funext z; simp,
      cfc_id ℝ ρB (show IsSelfAdjoint ρB from hρB.1.1), hρB.2, Complex.one_re]
  have hD : d + (cfc (fun z : ℝ => z * Real.log z) (Hfam p W 1)).trace.re =
      -(Real.log 2 * I) := by
    rw [hH1, hIdef, mutualInfo_cq p hp W hW, log_trace_cfc ρB hρB.1.1]
    have hd1 : ∀ x, ∑ k, -((hW x).1.1.eigenvalues k * Real.log ((hW x).1.1.eigenvalues k)) =
        Real.log 2 * QAlgorithms.vnEntropy (W x) := by
      intro x
      rw [Finset.sum_neg_distrib, ← trace_cfc_ud (hW x).1.1 _ _ (herm_ud (hW x).1.1)
        (fun z => z * Real.log z), log_trace_cfc _ (hW x).1.1, neg_neg]
    rw [hddef]
    simp only [hd1]
    have h5 : ∑ x, p x * (Real.log 2 * QAlgorithms.vnEntropy (W x)) =
        Real.log 2 * ∑ x, p x * QAlgorithms.vnEntropy (W x) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [h5, ← hρBdef]
    ring
  set G : ℝ → ℝ := fun β => (cfc (fun z : ℝ => z ^ β) (Hfam p W β)).trace.re with hGdef
  have hG1' : G 1 = 1 := hG1
  have hlogG : HasDerivAt (fun β => Real.log (G β)) (-(Real.log 2 * I)) 1 := by
    have := hG.log (by rw [hG1']; norm_num)
    rw [hD, hG1', div_one] at this
    exact this
  have hslope := hasDerivAt_iff_tendsto_slope.mp hlogG
  have hslope' : Tendsto (slope (fun β => Real.log (G β)) 1) (𝓝[>] 1)
      (𝓝 (-(Real.log 2 * I))) :=
    hslope.mono_left (nhdsWithin_mono _ (fun z hz => ne_of_gt hz))
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : -(Real.log 2 * I) < -(Real.log 2 * y) := by nlinarith
  have hev := hslope'.eventually (gt_mem_nhds hlt)
  have hGcont : ContinuousAt G 1 := hG.continuousAt
  have hGpos : ∀ᶠ β in 𝓝[>] (1:ℝ), 0 < G β := by
    have := hGcont.eventually (lt_mem_nhds (show (0:ℝ) < G 1 by rw [hG1']; norm_num))
    exact nhdsWithin_le_nhds this
  obtain ⟨β, ⟨hβslope, hβpos⟩, hβ1⟩ := ((hev.and hGpos).and self_mem_nhdsWithin).exists
  have hβ1' : (1:ℝ) < β := hβ1
  have hβ0 : 0 < β := by linarith
  refine ⟨1 - 1 / β, ?_, ?_, ?_⟩
  · have : 1 / β < 1 := by rw [div_lt_one hβ0]; exact hβ1'
    linarith
  · have : 0 < 1 / β := by positivity
    linarith
  · have h1t : 1 - (1 - 1 / β) = 1 / β := by ring
    have h1t' : 1 / (1 - (1 - 1 / β)) = β := by rw [h1t]; field_simp
    rw [h1t', h1t]
    change 1 / β * Real.logb 2 (G β) < -((1 - 1 / β) * y)
    rw [slope_def_field, hG1', Real.log_one, sub_zero] at hβslope
    have hb1 : 0 < β - 1 := by linarith
    have h3 : Real.log (G β) < -(Real.log 2 * y) * (β - 1) := by
      rwa [div_lt_iff₀ hb1] at hβslope
    rw [Real.logb]
    have key : 1 / β * (Real.log (G β) / Real.log 2) = Real.log (G β) / (β * Real.log 2) := by
      field_simp
    have key2 : -((1 - 1 / β) * y) = (-(Real.log 2 * y) * (β - 1)) / (β * Real.log 2) := by
      field_simp
    rw [key, key2]
    exact div_lt_div_of_pos_right h3 (by positivity)

end Limit3


section Blocks
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect

theorem typeII_blocks (a : ℝ) (p : X → ℝ) (ρs : X → Matrix B B ℂ) (hp : IsProbVec p)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) (n : ℕ) :
    ∑ x : Fin n → X, (∏ k, p (x k)) *
      (tensorProd (fun _ : Fin n => ∑ y, (p y : ℂ) • ρs y) * testQ (B := B) a x).trace.re ≤
      ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card (B × B)) * (2 : ℝ) ^ (-((n : ℝ) * a)) := by
  haveI := nonempty_of_density p ρs hp hρ
  set ρB := ∑ y, (p y : ℂ) • ρs y with hρBdef
  have hρB : QAlgorithms.IsDensityMatrix ρB := by
    have := rhoB_density p ρs hp hρ
    rwa [traceLeft_cqState] at this
  set c := (2:ℝ) ^ ((n:ℝ) * a) with hcdef
  have hc : 0 < c := by positivity
  set M := ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card (B × B))
  have hd : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hε : (0 : ℝ) < (1 / (Fintype.card B : ℝ)) ^ n := by positivity
  have hx : ∀ x : Fin n → X, (tensorProd (fun _ : Fin n => ρB) * testQ (B := B) a x).trace.re ≤
      c⁻¹ * M := by
    intro x
    have hdom0 : (S0 (B := B) n - tensorProd (fun _ : Fin n => ρB)).PosSemidef :=
      domination (fun _ : Fin n => ()) (fun _ => ρB) (fun _ => hρB)
    have h1 := trace_re_mul_le_of_psd' (testQ_psd a x).1 hdom0
    obtain ⟨_, _, _, h2⟩ := j1 (Sx (B := B) x) (S0 n) (Sx_psd x).1 (S0_psd n) (Sx_comm_S0 x)
      _ hε (Sx_pos x) c 1 hc one_pos
    calc (tensorProd (fun _ : Fin n => ρB) * testQ (B := B) a x).trace.re
        ≤ (S0 (B := B) n * testQ (B := B) a x).trace.re := h1
      _ ≤ c⁻¹ * (Sx (B := B) x).trace.re := h2
      _ ≤ c⁻¹ * M := mul_le_mul_of_nonneg_left (trace_Sx_le x) (inv_nonneg.mpr hc.le)
  calc ∑ x : Fin n → X, (∏ k, p (x k)) *
        (tensorProd (fun _ : Fin n => ρB) * testQ (B := B) a x).trace.re
      ≤ ∑ x : Fin n → X, (∏ k, p (x k)) * (c⁻¹ * M) :=
        Finset.sum_le_sum (fun x _ =>
          mul_le_mul_of_nonneg_left (hx x) (Finset.prod_nonneg (fun k _ => hp.1 _)))
    _ = c⁻¹ * M := by rw [← Finset.sum_mul, sum_iidProb p hp n, one_mul]
    _ = M * (2 : ℝ) ^ (-((n : ℝ) * a)) := by rw [Real.rpow_neg (by norm_num), hcdef]; ring

theorem typeI_blocks (a : ℝ) (p : X → ℝ) (ρs : X → Matrix B B ℂ) (hp : IsProbVec p)
    (hρ : ∀ x, QAlgorithms.IsDensityMatrix (ρs x)) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ) :
    ∑ x : Fin n → X, (∏ k, p (x k)) *
      (tensorProd (fun k => ρs (x k)) * (1 - testQ (B := B) a x)).trace.re ≤
      ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card (B × B)) *
        (((2:ℝ) ^ ((n:ℝ) * a)) ^ t *
        (((cfc (fun z : ℝ => z ^ (1 / (1 - t)))
          (∑ x, (p x : ℂ) • cfc (fun z : ℝ => z ^ (1 - t)) (ρs x))).trace.re) ^ (1 - t)) ^ n) := by
  haveI := nonempty_of_density p ρs hp hρ
  set c := (2:ℝ) ^ ((n:ℝ) * a) with hcdef
  have hc : 0 < c := by positivity
  have hd : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hε : (0 : ℝ) < (1 / (Fintype.card B : ℝ)) ^ n := by positivity
  set M0 := ((n : ℝ) + 1) ^ (Fintype.card Unit * Fintype.card (B × B)) with hM0
  have hx : ∀ x : Fin n → X, (tensorProd (fun k => ρs (x k)) *
      (1 - testQ (B := B) a x)).trace.re ≤ c ^ t *
        (cfc (fun z : ℝ => z ^ (1 - t)) (tensorProd (fun k => ρs (x k))) *
          cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re := by
    intro x
    have hρx : (tensorProd (fun k => ρs (x k))).PosSemidef :=
      tensorProd_psd _ (fun k => (hρ (x k)).1)
    have hcomm : Commute (tensorProd (fun k => ρs (x k))) (Sx (B := B) x) :=
      commute_ptr2_Xi x _ (fun π hπ => tensorProd_commute_permM x ρs π hπ)
    exact typeI_block _ _ _ hρx (Sx_psd x).1 (S0_psd n) (Sx_comm_S0 x) hcomm _ hε (Sx_pos x)
      (domination x ρs hρ) c t hc ht0 ht1
  set S := ∑ y, (p y : ℂ) • cfc (fun z : ℝ => z ^ (1 - t)) (ρs y) with hSdef
  have hSpsd : S.PosSemidef := by
    apply Finset.sum_induction _ (fun N : Matrix B B ℂ => N.PosSemidef)
    · intro x y hx hy; exact hx.add hy
    · exact PosSemidef.zero
    · intro x _; exact (cfc_rpow_psd (hρ x).1 _).smul (by exact_mod_cast hp.1 x)
  have hsum : ∑ x : Fin n → X, (∏ k, p (x k)) *
      (cfc (fun z : ℝ => z ^ (1 - t)) (tensorProd (fun k => ρs (x k))) *
        cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re =
      (tensorPow S n * cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re := by
    rw [← sum_tensorProd, Finset.sum_mul, trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [cfc_tensorProd_rpow _ (fun k => (hρ (x k)).1), smul_mul_assoc, trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
  have hHol := holder_trace (tensorPow S n) (S0 (B := B) n)
    (tensorProd_psd (fun _ : Fin n => S) (fun _ => hSpsd)) (S0_psd n) t ht0 ht1
  have hpow : cfc (fun z : ℝ => z ^ (1 / (1 - t))) (tensorPow S n) =
      tensorPow (cfc (fun z : ℝ => z ^ (1 / (1 - t))) S) n :=
    cfc_tensorProd_rpow (fun _ : Fin n => S) (fun _ => hSpsd) _
  have hS' := cfc_rpow_psd hSpsd (1 / (1 - t))
  set T := (cfc (fun z : ℝ => z ^ (1 / (1 - t))) S).trace.re with hT
  have hT0 : 0 ≤ T := by
    have h := hS'.trace_nonneg.1
    rw [Complex.zero_re] at h
    exact h
  have htrpow : (cfc (fun z : ℝ => z ^ (1 / (1 - t))) (tensorPow S n)).trace.re = T ^ n := by
    rw [hpow]
    show (tensorProd (fun _ : Fin n => cfc (fun z : ℝ => z ^ (1 / (1 - t))) S)).trace.re = T ^ n
    rw [trace_tensorProd, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      herm_trace_real hS'.1, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hS0tr := trace_S0_le (B := B) n
  have hS0nn : 0 ≤ (S0 (B := B) n).trace.re := by
    have h := (S0_psd (B := B) n).trace_nonneg.1
    rw [Complex.zero_re] at h
    exact h
  have hM01 : 1 ≤ M0 := by
    rw [hM0]; apply one_le_pow₀; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hS0t : (S0 (B := B) n).trace.re ^ t ≤ M0 := by
    calc (S0 (B := B) n).trace.re ^ t ≤ M0 ^ t := Real.rpow_le_rpow hS0nn hS0tr ht0.le
      _ ≤ M0 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM01 ht1.le
      _ = M0 := Real.rpow_one M0
  have hTn : (T ^ n) ^ (1 - t) = (T ^ (1 - t)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0, mul_comm, Real.rpow_mul hT0, Real.rpow_natCast]
  have hTt : 0 ≤ T ^ (1 - t) := Real.rpow_nonneg hT0 _
  have hct : 0 ≤ c ^ t := Real.rpow_nonneg hc.le t
  calc ∑ x : Fin n → X, (∏ k, p (x k)) *
        (tensorProd (fun k => ρs (x k)) * (1 - testQ (B := B) a x)).trace.re
      ≤ ∑ x : Fin n → X, (∏ k, p (x k)) * (c ^ t *
        (cfc (fun z : ℝ => z ^ (1 - t)) (tensorProd (fun k => ρs (x k))) *
          cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re) :=
        Finset.sum_le_sum (fun x _ =>
          mul_le_mul_of_nonneg_left (hx x) (Finset.prod_nonneg (fun k _ => hp.1 _)))
    _ = c ^ t * (tensorPow S n * cfc (fun z : ℝ => z ^ t) (S0 (B := B) n)).trace.re := by
        rw [← hsum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; ring
    _ ≤ c ^ t * ((T ^ n) ^ (1 - t) * (S0 (B := B) n).trace.re ^ t) := by
        apply mul_le_mul_of_nonneg_left _ hct
        rw [← htrpow]; exact hHol
    _ ≤ c ^ t * ((T ^ (1 - t)) ^ n * M0) := by
        apply mul_le_mul_of_nonneg_left _ hct
        rw [hTn]
        exact mul_le_mul_of_nonneg_left hS0t (pow_nonneg hTt n)
    _ = M0 * (c ^ t * (T ^ (1 - t)) ^ n) := by ring

end Blocks


section Code
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect

/-- codeword of message `m` read off the shared string `s` -/
def cw {M n : ℕ} (m : Fin M) (s : Fin (M * n) → X) : Fin n → X :=
  fun i => s (finProdFinEquiv (m, i))

noncomputable def Qm (a : ℝ) {M n : ℕ} (s : Fin (M * n) → X) (m : Fin M) :
    Matrix (Fin n → B) (Fin n → B) ℂ :=
  testQ (B := B) a (cw m s)

noncomputable def Ssum (a : ℝ) {M n : ℕ} (s : Fin (M * n) → X) :
    Matrix (Fin n → B) (Fin n → B) ℂ :=
  ∑ m, Qm (B := B) a s m

noncomputable def Gs (a : ℝ) {M n : ℕ} (s : Fin (M * n) → X) :
    Matrix (Fin n → B) (Fin n → B) ℂ :=
  QAlgorithms.Papers.Independent.Next46.P39.inverseSqrt (Ssum (B := B) a s)

noncomputable def Lam (a : ℝ) {M n : ℕ} (hM : 0 < M) (s : Fin (M * n) → X) (m : Fin M) :
    Matrix (Fin n → B) (Fin n → B) ℂ :=
  Gs (B := B) a s * Qm (B := B) a s m * Gs (B := B) a s +
    (if m = ⟨0, hM⟩ then 1 - Gs (B := B) a s * Ssum (B := B) a s * Gs (B := B) a s else 0)

theorem Ssum_psd (a : ℝ) {M n : ℕ} (s : Fin (M * n) → X) : (Ssum (B := B) a s).PosSemidef := by
  unfold Ssum
  apply Finset.sum_induction _ (fun N : Matrix (Fin n → B) (Fin n → B) ℂ => N.PosSemidef)
  · intro x y hx hy; exact hx.add hy
  · exact PosSemidef.zero
  · intro m _; exact (testQ_psd a _).1

theorem Gs_ud (a : ℝ) {M n : ℕ} (s : Fin (M * n) → X) :
    Gs (B := B) a s = ud (Ssum_psd (B := B) a s).1.eigenvectorUnitary
      (fun k => (Real.sqrt ((Ssum_psd (B := B) a s).1.eigenvalues k))⁻¹) := by
  unfold Gs QAlgorithms.Papers.Independent.Next46.P39.inverseSqrt
  rw [cfc_udiag _ (Ssum_psd a s).1 _ _ (herm_ud (Ssum_psd a s).1)]
  rfl

theorem Gs_herm (a : ℝ) {M n : ℕ} (s : Fin (M * n) → X) : (Gs (B := B) a s)ᴴ = Gs (B := B) a s := by
  rw [Gs_ud]; exact ud_herm _ _

theorem GSG_ud (a : ℝ) {M n : ℕ} (s : Fin (M * n) → X) :
    Gs (B := B) a s * Ssum (B := B) a s * Gs (B := B) a s =
      ud (Ssum_psd (B := B) a s).1.eigenvectorUnitary
        (fun k => (Real.sqrt ((Ssum_psd (B := B) a s).1.eigenvalues k))⁻¹ *
          (Ssum_psd (B := B) a s).1.eigenvalues k *
          (Real.sqrt ((Ssum_psd (B := B) a s).1.eigenvalues k))⁻¹) := by
  set U := (Ssum_psd (B := B) a s).1.eigenvectorUnitary
  set ev := (Ssum_psd (B := B) a s).1.eigenvalues
  have hS : Ssum (B := B) a s = ud U ev := herm_ud (Ssum_psd (B := B) a s).1
  have hG : Gs (B := B) a s = ud U (fun k => (Real.sqrt (ev k))⁻¹) := Gs_ud a s
  rw [hG, hS, ud_mul, ud_mul]

theorem one_sub_GSG_psd (a : ℝ) {M n : ℕ} (s : Fin (M * n) → X) :
    (1 - Gs (B := B) a s * Ssum (B := B) a s * Gs (B := B) a s).PosSemidef := by
  rw [GSG_ud, ← ud_one (Ssum_psd (B := B) a s).1.eigenvectorUnitary, ud_sub]
  apply ud_psd
  intro k
  set v := (Ssum_psd (B := B) a s).1.eigenvalues k
  have hv : 0 ≤ v := (Ssum_psd (B := B) a s).eigenvalues_nonneg k
  rcases hv.eq_or_lt with h | h
  · rw [← h]; simp
  · have hs : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    have : (Real.sqrt v)⁻¹ * v * (Real.sqrt v)⁻¹ = 1 := by
      field_simp
      nlinarith [Real.sq_sqrt h.le, Real.mul_self_sqrt h.le]
    rw [this]; norm_num

theorem Lam_psd (a : ℝ) {M n : ℕ} (hM : 0 < M) (s : Fin (M * n) → X) (m : Fin M) :
    (Lam (B := B) a hM s m).PosSemidef := by
  unfold Lam
  apply PosSemidef.add
  · have := (testQ_psd (B := B) a (cw m s)).1.conjTranspose_mul_mul_same (Gs (B := B) a s)
    rwa [Gs_herm] at this
  · split_ifs
    · exact one_sub_GSG_psd a s
    · exact PosSemidef.zero

theorem Lam_sum (a : ℝ) {M n : ℕ} (hM : 0 < M) (s : Fin (M * n) → X) :
    ∑ m, Lam (B := B) a hM s m = 1 := by
  unfold Lam
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨0, hM⟩ : Fin M), if_pos (Finset.mem_univ _),
    ← Finset.sum_mul, ← Finset.mul_sum]
  unfold Ssum
  abel

theorem Lam_povm (a : ℝ) {M n : ℕ} (hM : 0 < M) (s : Fin (M * n) → X) :
    IsPOVM (Lam (B := B) a hM s) :=
  ⟨Lam_psd a hM s, Lam_sum a hM s⟩

/-- Hayashi–Nagaoka for one value of the shared randomness -/
theorem hn_bound [Nonempty B] (a : ℝ) {M n : ℕ} (hM : 0 < M) (s : Fin (M * n) → X) (m : Fin M)
    (ρ : Matrix (Fin n → B) (Fin n → B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    1 - (Lam (B := B) a hM s m * ρ).trace.re ≤
      2 * ((1 - Qm (B := B) a s m) * ρ).trace.re +
        4 * ∑ m' ∈ Finset.univ.erase m, (Qm (B := B) a s m' * ρ).trace.re := by
  have hrest : Ssum (B := B) a s - Qm (B := B) a s m =
      ∑ m' ∈ Finset.univ.erase m, Qm (B := B) a s m' := by
    unfold Ssum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    abel
  have hrest_psd : (Ssum (B := B) a s - Qm (B := B) a s m).PosSemidef := by
    rw [hrest]
    apply Finset.sum_induction _ (fun N : Matrix (Fin n → B) (Fin n → B) ℂ => N.PosSemidef)
    · intro x y hx hy; exact hx.add hy
    · exact PosSemidef.zero
    · intro m' _; exact (testQ_psd a _).1
  have hHN := QAlgorithms.Papers.Independent.Gap48.P38.lemma4_hayashiNagaoka (Fin n → B)
    (Qm (B := B) a s m) (Ssum (B := B) a s) (testQ_psd (B := B) a (cw m s)) hrest_psd
  set Q := Qm (B := B) a s m with hQ
  set S := Ssum (B := B) a s with hS
  have hHN' : ((2 : ℂ) • (1 - Q) + (4 : ℂ) • (S - Q) -
      (1 - Gs (B := B) a s * Q * Gs (B := B) a s)).PosSemidef := hHN
  set G := Gs (B := B) a s with hG
  have h1 := trace_psd_mul_nonneg hHN' hρ.1
  have e1 : ((1 - G * Q * G) * ρ).trace.re = 1 - (G * Q * G * ρ).trace.re := by
    rw [sub_mul, one_mul, trace_sub, Complex.sub_re, hρ.2, Complex.one_re]
  have hD : (((2 : ℂ) • (1 - Q) + (4 : ℂ) • (S - Q) - (1 - G * Q * G)) * ρ).trace.re =
      2 * ((1 - Q) * ρ).trace.re + 4 * ((S - Q) * ρ).trace.re -
        (1 - (G * Q * G * ρ).trace.re) := by
    rw [sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, trace_sub, trace_add, trace_smul,
      trace_smul, Complex.sub_re, Complex.add_re, e1]
    simp
  rw [hD] at h1
  have hsum : ((S - Q) * ρ).trace.re =
      ∑ m' ∈ Finset.univ.erase m, (Qm (B := B) a s m' * ρ).trace.re := by
    rw [hrest, Finset.sum_mul, trace_sum, Complex.re_sum]
  have h2 : 0 ≤ ((if m = ⟨0, hM⟩ then 1 - G * S * G else 0) * ρ).trace.re := by
    split_ifs
    · exact trace_psd_mul_nonneg (one_sub_GSG_psd a s) hρ.1
    · simp
  have hLam : (Lam (B := B) a hM s m * ρ).trace.re = (G * Q * G * ρ).trace.re +
      ((if m = ⟨0, hM⟩ then 1 - G * S * G else 0) * ρ).trace.re := by
    unfold Lam; rw [add_mul, trace_add, Complex.add_re]
  rw [hLam, ← hsum]
  linarith

end Code


section Avg
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect

def blkEquiv (M n : ℕ) : (Fin (M * n) → X) ≃ (Fin M → Fin n → X) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl X)).trans (Equiv.curry (Fin M) (Fin n) X)

theorem cw_eq {M n : ℕ} (m : Fin M) (s : Fin (M * n) → X) : cw m s = blkEquiv M n s m := rfl

theorem iidProb_blk (p : X → ℝ) {M n : ℕ} (s : Fin (M * n) → X) :
    iidProb p s = ∏ m, ∏ i, p (blkEquiv M n s m i) := by
  unfold iidProb
  rw [← Fintype.prod_prod_type']
  exact (Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm

theorem sum_prod_one {R : Type} [CommSemiring R] {M : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : Y → R) (hP : ∑ y, P y = 1) (m : Fin M) (v : Y → R) :
    ∑ c : Fin M → Y, (∏ j, P (c j)) * v (c m) = ∑ y, P y * v y := by
  have h1 : ∀ c : Fin M → Y, (∏ j, P (c j)) * v (c m) =
      ∏ j, (P (c j) * (if j = m then v (c j) else 1)) := by
    intro c
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ m, if_pos (Finset.mem_univ _)]
  simp_rw [h1]
  have hexp := Finset.prod_univ_sum (fun _ : Fin M => (Finset.univ : Finset Y))
    (fun j y => P y * (if j = m then v y else 1))
  rw [Fintype.piFinset_univ] at hexp
  rw [← hexp]
  have h2 : ∀ j, ∑ y, P y * (if j = m then v y else 1) = if j = m then ∑ y, P y * v y else 1 := by
    intro j
    split_ifs with h
    · rfl
    · simp [hP]
  simp_rw [h2]
  rw [Finset.prod_ite_eq' Finset.univ m, if_pos (Finset.mem_univ _)]

theorem sum_prod_two {R : Type} [CommSemiring R] {M : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : Y → R) (hP : ∑ y, P y = 1) (m m' : Fin M) (hmm : m' ≠ m) (u v : Y → R) :
    ∑ c : Fin M → Y, (∏ j, P (c j)) * u (c m') * v (c m) =
      (∑ y, P y * u y) * ∑ y, P y * v y := by
  have h1 : ∀ c : Fin M → Y, (∏ j, P (c j)) * u (c m') * v (c m) =
      ∏ j, (P (c j) * (if j = m' then u (c j) else 1) * (if j = m then v (c j) else 1)) := by
    intro c
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ m',
      Finset.prod_ite_eq' Finset.univ m, if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  simp_rw [h1]
  have hexp := Finset.prod_univ_sum (fun _ : Fin M => (Finset.univ : Finset Y))
    (fun j y => P y * (if j = m' then u y else 1) * (if j = m then v y else 1))
  rw [Fintype.piFinset_univ] at hexp
  rw [← hexp]
  have h2 : ∀ j, ∑ y, P y * (if j = m' then u y else 1) * (if j = m then v y else 1) =
      (if j = m' then ∑ y, P y * u y else 1) * (if j = m then ∑ y, P y * v y else 1) := by
    intro j
    by_cases h' : j = m'
    · subst h'; simp [hmm]
    · by_cases h : j = m
      · subst h; simp [h']
      · simp [h, h', hP]
  simp_rw [h2]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ m', Finset.prod_ite_eq' Finset.univ m,
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]

theorem avg_one (p : X → ℝ) (hp : IsProbVec p) {M n : ℕ} (m : Fin M) (F : (Fin n → X) → ℝ) :
    ∑ s : Fin (M * n) → X, iidProb p s * F (cw m s) = ∑ x : Fin n → X, (∏ i, p (x i)) * F x := by
  rw [← (blkEquiv M n).symm.sum_comp]
  simp only [iidProb_blk, cw_eq, Equiv.apply_symm_apply]
  exact sum_prod_one (fun x : Fin n → X => ∏ i, p (x i)) (sum_iidProb p hp n) m F

theorem avg_two {N : Type} [Fintype N] (p : X → ℝ) (hp : IsProbVec p) {M n : ℕ} (m m' : Fin M)
    (hmm : m' ≠ m) (A Bm : (Fin n → X) → Matrix N N ℂ) :
    ∑ s : Fin (M * n) → X, (iidProb p s : ℂ) * (A (cw m' s) * Bm (cw m s)).trace =
      ((∑ x : Fin n → X, ((∏ i, p (x i) : ℝ) : ℂ) • A x) *
        (∑ x : Fin n → X, ((∏ i, p (x i) : ℝ) : ℂ) • Bm x)).trace := by
  set P : (Fin n → X) → ℂ := fun x => ((∏ i, p (x i) : ℝ) : ℂ) with hPdef
  have hP : ∑ x : Fin n → X, P x = 1 := by
    simp only [hPdef]
    rw [← Complex.ofReal_sum, sum_iidProb p hp n, Complex.ofReal_one]
  have hR : ((∑ x, P x • A x) * (∑ x, P x • Bm x)).trace =
      ∑ i, ∑ j, (∑ x, P x * A x i j) * (∑ x, P x * Bm x j i) := by
    simp only [trace, diag_apply, mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hR, ← (blkEquiv M n).symm.sum_comp]
  have hL : ∀ c : Fin M → Fin n → X,
      (iidProb p ((blkEquiv M n).symm c) : ℂ) *
        (A (cw m' ((blkEquiv M n).symm c)) * Bm (cw m ((blkEquiv M n).symm c))).trace =
      ∑ i, ∑ j, (∏ k, P (c k)) * A (c m') i j * Bm (c m) j i := by
    intro c
    rw [iidProb_blk, cw_eq, cw_eq, Equiv.apply_symm_apply]
    simp only [hPdef, trace, diag_apply, mul_apply, Finset.mul_sum, Complex.ofReal_prod]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  rw [Finset.sum_congr rfl (fun c _ => hL c)]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  exact sum_prod_two P hP m m' hmm (fun x => A x i j) (fun x => Bm x j i)

end Avg


section CodeErr
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect

theorem code_error_bound [Nonempty B] (a : ℝ) {M n : ℕ} (hM : 0 < M) (p : X → ℝ)
    (hp : IsProbVec p) (W : X → Matrix B B ℂ) (hW : ∀ x, QAlgorithms.IsDensityMatrix (W x))
    (m : Fin M) :
    1 - ∑ s : Fin (M * n) → X, iidProb p s *
        (Lam (B := B) a hM s m * tensorProd (fun i => W (cw m s i))).trace.re ≤
      2 * ∑ x : Fin n → X, (∏ i, p (x i)) *
          (tensorProd (fun k => W (x k)) * (1 - testQ (B := B) a x)).trace.re +
      4 * ((M : ℝ) - 1) * ∑ x : Fin n → X, (∏ i, p (x i)) *
          (tensorProd (fun _ : Fin n => ∑ y, (p y : ℂ) • W y) * testQ (B := B) a x).trace.re := by
  have hsum1 : ∑ s : Fin (M * n) → X, iidProb p s = 1 := sum_iidProb p hp (M * n)
  have hP0 : ∀ s : Fin (M * n) → X, 0 ≤ iidProb p s :=
    fun s => Finset.prod_nonneg (fun j _ => hp.1 _)
  have hρ : ∀ s : Fin (M * n) → X, QAlgorithms.IsDensityMatrix (tensorProd (fun i => W (cw m s i))) := by
    intro s
    refine ⟨tensorProd_psd _ (fun i => (hW _).1), ?_⟩
    rw [trace_tensorProd]
    simp [(hW _).2]
  -- step 1: pointwise HN
  have step1 : 1 - ∑ s : Fin (M * n) → X, iidProb p s *
        (Lam (B := B) a hM s m * tensorProd (fun i => W (cw m s i))).trace.re ≤
      ∑ s : Fin (M * n) → X, iidProb p s *
        (2 * ((1 - Qm (B := B) a s m) * tensorProd (fun i => W (cw m s i))).trace.re +
          4 * ∑ m' ∈ Finset.univ.erase m,
            (Qm (B := B) a s m' * tensorProd (fun i => W (cw m s i))).trace.re) := by
    have e : 1 - ∑ s : Fin (M * n) → X, iidProb p s *
        (Lam (B := B) a hM s m * tensorProd (fun i => W (cw m s i))).trace.re =
        ∑ s : Fin (M * n) → X, iidProb p s *
          (1 - (Lam (B := B) a hM s m * tensorProd (fun i => W (cw m s i))).trace.re) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1]
    rw [e]
    exact Finset.sum_le_sum (fun s _ =>
      mul_le_mul_of_nonneg_left (hn_bound a hM s m _ (hρ s)) (hP0 s))
  refine step1.trans (le_of_eq ?_)
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · -- type I part
    have : ∀ s : Fin (M * n) → X, iidProb p s *
        (2 * ((1 - Qm (B := B) a s m) * tensorProd (fun i => W (cw m s i))).trace.re) =
        2 * (iidProb p s * (fun x : Fin n → X =>
          (tensorProd (fun k => W (x k)) * (1 - testQ (B := B) a x)).trace.re) (cw m s)) := by
      intro s
      simp only [Qm]
      rw [trace_mul_comm]; ring
    rw [Finset.sum_congr rfl (fun s _ => this s), ← Finset.mul_sum]
    congr 1
    exact avg_one p hp m (fun x : Fin n → X =>
      (tensorProd (fun k => W (x k)) * (1 - testQ (B := B) a x)).trace.re)
  · -- type II part
    have hII : ∀ m' ∈ Finset.univ.erase m, ∑ s : Fin (M * n) → X, iidProb p s *
        (Qm (B := B) a s m' * tensorProd (fun i => W (cw m s i))).trace.re =
        ∑ x : Fin n → X, (∏ i, p (x i)) *
          (tensorProd (fun _ : Fin n => ∑ y, (p y : ℂ) • W y) * testQ (B := B) a x).trace.re := by
      intro m' hm'
      have hmm : m' ≠ m := Finset.ne_of_mem_erase hm'
      have h2 := avg_two (n := n) p hp m m' hmm (fun x : Fin n → X => testQ (B := B) a x)
        (fun x : Fin n → X => tensorProd (fun k => W (x k)))
      have h3 := congrArg Complex.re h2
      simp only [Complex.re_sum, Complex.re_ofReal_mul] at h3
      simp only [Qm]
      rw [h3, sum_tensorProd, Finset.sum_mul, trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [smul_mul_assoc, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, trace_mul_comm]
      rfl
    have e2 : ∑ s : Fin (M * n) → X, iidProb p s * (4 * ∑ m' ∈ Finset.univ.erase m,
        (Qm (B := B) a s m' * tensorProd (fun i => W (cw m s i))).trace.re) =
        4 * ∑ m' ∈ Finset.univ.erase m, ∑ s : Fin (M * n) → X, iidProb p s *
          (Qm (B := B) a s m' * tensorProd (fun i => W (cw m s i))).trace.re := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m' _
      apply Finset.sum_congr rfl; intro s _
      ring
    rw [e2, Finset.sum_congr rfl hII, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hM.ne'),
      Nat.cast_one]
    ring

end CodeErr


section Asym
open Filter Topology

theorem tendsto_poly_geom (k : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => ((n:ℝ) + 1) ^ k * (2:ℝ) ^ (-((n:ℝ) * κ))) atTop (𝓝 0) := by
  set r := (2:ℝ) ^ (-κ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := r)
    (by rw [abs_of_pos hr0]; exact hr1)
  have h2 := (h1.comp (tendsto_add_atTop_nat 1)).const_mul r⁻¹
  rw [mul_zero] at h2
  refine Tendsto.congr (fun n => ?_) h2
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  have e : (2:ℝ) ^ (-((n:ℝ) * κ)) = r ^ n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1; ring
  rw [e, pow_succ]
  field_simp

theorem tendsto_delta (C : ℝ) :
    Tendsto (fun n : ℕ => C * Real.logb 2 ((n:ℝ) + 1) / n) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hn : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ)))
  have h2 := (h.comp hn).const_mul (C / Real.log 2)
  rw [mul_zero] at h2
  refine Tendsto.congr (fun n => ?_) h2
  simp only [Function.comp, pow_one, Real.logb]
  ring

end Asym

section Final10
variable {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
open UnivCorrDetect

noncomputable def aSeq (X B : Type) [Fintype X] [Fintype B] (R : ℝ) (n : ℕ) : ℝ :=
  R + (((Fintype.card X * Fintype.card (B × B) : ℕ) : ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1) / n

theorem msgCount_pos (R : ℝ) (n : ℕ) : 0 < msgCount R n := by
  unfold msgCount; exact Nat.ceil_pos.mpr (by positivity)

theorem msgCount_sub_le (R : ℝ) (n : ℕ) :
    ((msgCount R n : ℕ) : ℝ) - 1 ≤ (2:ℝ) ^ ((n:ℝ) * R) := by
  unfold msgCount
  have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2 ^ ((n:ℝ) * R) by positivity)
  linarith

noncomputable def theCode (X B : Type) [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (R : ℝ) (n : ℕ) : SRCode X B n (msgCount R n) where
  k := msgCount R n * n
  f := fun m s => cw m s
  Λ := fun s m => Lam (B := B) (aSeq X B R n) (msgCount_pos R n) s m
  povm := fun s => Lam_povm _ _ s

theorem theCode_error (R : ℝ) (n : ℕ) (p : X → ℝ) (W : X → Matrix B B ℂ) (m : Fin (msgCount R n)) :
    (theCode X B R n).error p W m = 1 - ∑ s : Fin (msgCount R n * n) → X, iidProb p s *
      (Lam (B := B) (aSeq X B R n) (msgCount_pos R n) s m *
        tensorProd (fun i => W (cw m s i))).trace.re := rfl

/-- the type-II term after the rate cancellation -/
theorem typeII_rate (R : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (2:ℝ) ^ ((n:ℝ) * R) * (((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card (B × B)) *
      (2 : ℝ) ^ (-((n : ℝ) * aSeq X B R n))) = 1 / ((n:ℝ) + 1) ^ 2 := by
  set k1 := Fintype.card X * Fintype.card (B × B) with hk1
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by linarith
  have e1 : (n:ℝ) * aSeq X B R n = (n:ℝ) * R + ((k1 : ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1) := by
    unfold aSeq; rw [← hk1]; field_simp; try ring
  rw [e1, neg_add, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  have e2 : (2:ℝ) ^ (-(((k1 : ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1))) = ((n:ℝ) + 1) ^ (-((k1:ℝ) + 2)) := by
    rw [show -(((k1 : ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1)) = Real.logb 2 ((n:ℝ) + 1) * (-((k1:ℝ) + 2))
      by ring, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num) hn1]
  rw [e2]
  have e3 : ((n:ℝ) + 1) ^ k1 * ((n:ℝ) + 1) ^ (-((k1:ℝ) + 2)) = 1 / ((n:ℝ) + 1) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn1, show (k1 : ℝ) + -((k1:ℝ) + 2) = -2 by ring,
      Real.rpow_neg hn1.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    simp
  have e4 : (2:ℝ) ^ ((n:ℝ) * R) * (2:ℝ) ^ (-((n:ℝ) * R)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; simp
  calc (2:ℝ) ^ ((n:ℝ) * R) * (((n:ℝ) + 1) ^ k1 * ((2:ℝ) ^ (-((n:ℝ) * R)) *
        ((n:ℝ) + 1) ^ (-((k1:ℝ) + 2))))
      = ((2:ℝ) ^ ((n:ℝ) * R) * (2:ℝ) ^ (-((n:ℝ) * R))) *
          (((n:ℝ) + 1) ^ k1 * ((n:ℝ) + 1) ^ (-((k1:ℝ) + 2))) := by ring
    _ = 1 / ((n:ℝ) + 1) ^ 2 := by rw [e3, e4, one_mul]

end Final10

end W357

open UnivCorrDetect

set_option maxHeartbeats 1000000 in
theorem solution (X B : Type) [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (R : ℝ) :
    ∃ code : (n : ℕ) → SRCode X B n (msgCount R n),
      ∀ (W : X → Matrix B B ℂ) (p : X → ℝ), (∀ x, QAlgorithms.IsDensityMatrix (W x)) →
        IsProbVec p → R < DattaDiscord.mutualInfo (cqState p W) →
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m, (code n).error p W m ≤ ε := by
  refine ⟨W357.theCode X B R, ?_⟩
  intro W p hW hp hR ε hε
  haveI := W357.nonempty_of_density p W hp hW
  obtain ⟨t, ht0, ht1, hL⟩ := W357.renyi_limit p hp W hW R hR
  set T := (cfc (fun z : ℝ => z ^ (1 / (1 - t)))
    (∑ x, (p x : ℂ) • cfc (fun z : ℝ => z ^ (1 - t)) (W x))).trace.re with hTdef
  set L := (1 - t) * Real.logb 2 T with hLdef
  set g := -L / t - R with hgdef
  have hg : 0 < g := by
    have h1 : R < -L / t := by rw [lt_div_iff₀ ht0]; linarith
    rw [hgdef]; linarith
  have hLg : L = -(t * (R + g)) := by rw [hgdef]; field_simp; ring
  set κ := t * g / 2 with hκdef
  have hκ : 0 < κ := by positivity
  set k0 := Fintype.card Unit * Fintype.card (B × B) with hk0
  set k1 := Fintype.card X * Fintype.card (B × B) with hk1
  have hT0 : 0 ≤ T := by
    have hS : (∑ x, (p x : ℂ) • cfc (fun z : ℝ => z ^ (1 - t)) (W x)).PosSemidef := by
      apply Finset.sum_induction _ (fun N : Matrix B B ℂ => N.PosSemidef)
      · intro x y hx hy; exact hx.add hy
      · exact Matrix.PosSemidef.zero
      · intro x _; exact (W357.cfc_rpow_psd (hW x).1 _).smul (by exact_mod_cast hp.1 x)
    have h := (W357.cfc_rpow_psd hS (1 / (1 - t))).trace_nonneg.1
    rw [Complex.zero_re] at h; exact h
  have hTL : T ^ (1 - t) ≤ (2:ℝ) ^ L := by
    rcases hT0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith)]; positivity
    · rw [hLdef, mul_comm, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) h]
  have hA : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (((n:ℝ) + 1) ^ k0 * (2:ℝ) ^ (-((n:ℝ) * κ))) < ε / 2 := by
    have := (W357.tendsto_poly_geom k0 κ hκ).const_mul 2
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by linarith))
  have hB : ∀ᶠ n : ℕ in Filter.atTop, (4:ℝ) / n < ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)).eventually (gt_mem_nhds (by linarith))
  have hC : ∀ᶠ n : ℕ in Filter.atTop, ((k1:ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1) / n < g / 2 :=
    (W357.tendsto_delta ((k1:ℝ) + 2)).eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hA.and (hB.and (hC.and (Filter.eventually_ge_atTop 1))))
  refine ⟨N₀, fun n hn m => ?_⟩
  obtain ⟨hAn, hBn, hCn, hDn⟩ := hN₀ n hn
  rw [W357.theCode_error]
  set a := W357.aSeq X B R n with hadef
  have hE := W357.code_error_bound (n := n) a (W357.msgCount_pos R n) p hp W hW m
  have hI := W357.typeI_blocks (B := B) a p W hp hW t ht0 ht1 n
  rw [← hTdef] at hI
  have hII := W357.typeII_blocks (B := B) a p W hp hW n
  set TI := ∑ x : Fin n → X, (∏ i, p (x i)) *
    (tensorProd (fun k => W (x k)) * (1 - W357.testQ (B := B) a x)).trace.re with hTIdef
  set TII := ∑ x : Fin n → X, (∏ i, p (x i)) *
    (tensorProd (fun _ : Fin n => ∑ y, (p y : ℂ) • W y) * W357.testQ (B := B) a x).trace.re
    with hTIIdef
  have hρB : (∑ y, (p y : ℂ) • W y).PosSemidef := by
    apply Finset.sum_induction _ (fun N : Matrix B B ℂ => N.PosSemidef)
    · intro x y hx hy; exact hx.add hy
    · exact Matrix.PosSemidef.zero
    · intro x _; exact (hW x).1.smul (by exact_mod_cast hp.1 x)
  have hTII0 : 0 ≤ TII := by
    apply Finset.sum_nonneg; intro x _
    apply mul_nonneg (Finset.prod_nonneg (fun i _ => hp.1 _))
    exact W357.trace_psd_mul_nonneg (W357.tensorProd_psd _ (fun _ => hρB))
      (W357.testQ_psd (B := B) a x).1
  -- type I estimate
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hdelta : a = R + ((k1:ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1) / n := by
    rw [hadef]; unfold W357.aSeq; rw [← hk1]
  have hexp : a * t + L ≤ -κ := by
    have h1 : t * (((k1:ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1) / n) ≤ t * (g / 2) :=
      mul_le_mul_of_nonneg_left hCn.le ht0.le
    have e : a * t + L = t * (((k1:ℝ) + 2) * Real.logb 2 ((n:ℝ) + 1) / n) - t * g := by
      rw [hdelta, hLg]; ring
    rw [e, hκdef]
    linarith
  have hcT : ((2:ℝ) ^ ((n:ℝ) * a)) ^ t * (T ^ (1 - t)) ^ n ≤ (2:ℝ) ^ (-((n:ℝ) * κ)) := by
    have h1 : ((2:ℝ) ^ ((n:ℝ) * a)) ^ t = (2:ℝ) ^ ((n:ℝ) * a * t) := by
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    have h2 : (T ^ (1 - t)) ^ n ≤ (2:ℝ) ^ (L * n) := by
      calc (T ^ (1 - t)) ^ n ≤ ((2:ℝ) ^ L) ^ n :=
            pow_le_pow_left₀ (Real.rpow_nonneg hT0 _) hTL n
        _ = (2:ℝ) ^ (L * n) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    calc ((2:ℝ) ^ ((n:ℝ) * a)) ^ t * (T ^ (1 - t)) ^ n
        ≤ (2:ℝ) ^ ((n:ℝ) * a * t) * (2:ℝ) ^ (L * n) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2:ℝ) ^ ((n:ℝ) * a * t + L * n) := by
          rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      _ ≤ (2:ℝ) ^ (-((n:ℝ) * κ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
  have hM0 : (0:ℝ) ≤ ((n:ℝ) + 1) ^ k0 := by positivity
  have hTIb : 2 * TI ≤ 2 * (((n:ℝ) + 1) ^ k0 * (2:ℝ) ^ (-((n:ℝ) * κ))) := by
    have := hI.trans (mul_le_mul_of_nonneg_left hcT hM0)
    linarith
  -- type II estimate
  have hMsub := W357.msgCount_sub_le R n
  have hMsub0 : (0:ℝ) ≤ ((msgCount R n : ℕ) : ℝ) - 1 := by
    have := W357.msgCount_pos R n
    have : (1:ℝ) ≤ ((msgCount R n : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hrate := W357.typeII_rate (X := X) (B := B) R n hDn
  have hIIb : 4 * (((msgCount R n : ℕ) : ℝ) - 1) * TII ≤ 4 / n := by
    have h1 : (((msgCount R n : ℕ) : ℝ) - 1) * TII ≤ (2:ℝ) ^ ((n:ℝ) * R) *
        (((n : ℝ) + 1) ^ k1 * (2 : ℝ) ^ (-((n : ℝ) * a))) :=
      mul_le_mul hMsub hII hTII0 (by positivity)
    rw [hrate] at h1
    have hnpos : (0:ℝ) < n := by exact_mod_cast hDn
    have h2 : 1 / ((n:ℝ) + 1) ^ 2 ≤ 1 / n := by
      apply one_div_le_one_div_of_le hnpos
      nlinarith
    calc 4 * (((msgCount R n : ℕ) : ℝ) - 1) * TII
        = 4 * ((((msgCount R n : ℕ) : ℝ) - 1) * TII) := by ring
      _ ≤ 4 * (1 / (n:ℝ)) := mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
      _ = 4 / n := by ring
  linarith
