-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.expected_incidence_dim
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:49:34.187397+00:00
-- url     : https://prove2.me/submissions/4d211ec7-95b0-4752-88d9-b26d8e2d6df1

import Mathlib
import Definitions.hex_d0.hex_58.Def_WeightedSpectralSketch_LowerBound_Leverage
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_cf.hex_84.Def_WeightedSpectralSketch_LowerBound_Anchor
import Theorems.hex_de.hex_da.Thm_RHLinalg_finrank_le_posIndex_of_posDefOn
import Theorems.hex_d1.hex_c2.Thm_RHLinalg_posDefOn_range_hermPosPart
import Theorems.hex_72.hex_36.Thm_RHLinalg_rank_specMap

open Matrix

namespace WeightedSpectralSketch.LowerBound.INRAux

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma hermForm_real (A : Matrix n n ℝ) (x : n → ℝ) : RHLinalg.hermForm A x = x ⬝ᵥ (A *ᵥ x) := by
  simp [RHLinalg.hermForm]

lemma posIndex_eq_finrank {D : Matrix n n ℝ} (hD : D.IsHermitian) :
    RHLinalg.posIndex hD =
      Module.finrank ℝ (LinearMap.range (RHLinalg.hermPosPart hD).mulVecLin) := by
  change _ = (RHLinalg.hermPosPart hD).rank
  unfold RHLinalg.hermPosPart
  rw [RHLinalg.rank_specMap]
  unfold RHLinalg.posIndex
  congr 1
  ext i
  simp [posPart_eq_zero, not_le]

lemma psd_mulVec_eq_zero {M : Matrix n n ℝ} (hM : M.PosSemidef) {v : n → ℝ}
    (hv : v ⬝ᵥ (M *ᵥ v) = 0) : M *ᵥ v = 0 := by
  have hsym : Mᵀ = M := by
    have := hM.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hnn : ∀ y : n → ℝ, 0 ≤ y ⬝ᵥ (M *ᵥ y) := fun y => by
    simpa using hM.dotProduct_mulVec_nonneg y
  set y := M *ᵥ v
  set a := y ⬝ᵥ (M *ᵥ v)
  set c := y ⬝ᵥ (M *ᵥ y)
  have hc : 0 ≤ c := hnn y
  have hsymdot : v ⬝ᵥ (M *ᵥ y) = a := by
    simp only [a]
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  have key : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * c := by
    intro t
    have := hnn (v + t • y)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hv, hsymdot] at this
    nlinarith [this]
  have h1 := key (-a / (c + 1))
  have ha : a = 0 := by
    have hc1 : 0 < c + 1 := by linarith
    have : 0 ≤ (2 * (-a / (c + 1)) * a + (-a / (c + 1)) ^ 2 * c) * (c + 1) ^ 2 :=
      mul_nonneg h1 (by positivity)
    have e : (2 * (-a / (c + 1)) * a + (-a / (c + 1)) ^ 2 * c) * (c + 1) ^ 2 =
        -(a ^ 2) * (c + 2) := by
      field_simp; ring
    rw [e] at this
    nlinarith [sq_nonneg a]
  -- a = |Mv|^2
  have : y ⬝ᵥ y = 0 := by simpa [a, y] using ha
  exact dotProduct_self_eq_zero.mp this


lemma quad_conj (F A : Matrix n n ℝ) (x : n → ℝ) :
    (F *ᵥ x) ⬝ᵥ (A *ᵥ (F *ᵥ x)) = x ⬝ᵥ ((Fᵀ * A * F) *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

lemma star_eq_tr (A : Matrix n n ℝ) : star A = Aᵀ := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

theorem main66 (M N : Matrix n n ℝ) (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (RHLinalg.posIndex (hM.isHermitian.sub hN.isHermitian) : ℝ) ≤
      2 * (hermPinv (hM.isHermitian.add hN.isHermitian) * M).trace := by
  set hS := hM.isHermitian.add hN.isHermitian with hS_def
  set hD := hM.isHermitian.sub hN.isHermitian with hD_def
  set U : Matrix n n ℝ := (hS.eigenvectorUnitary : Matrix n n ℝ) with hU
  set μ := hS.eigenvalues with hμ_def
  have hUU : U * Uᵀ = 1 := by rw [← star_eq_tr]; exact Unitary.coe_mul_star_self _
  have hUU' : Uᵀ * U = 1 := by rw [← star_eq_tr]; exact Unitary.coe_star_mul_self _
  have hspec : M + N = U * diagonal μ * Uᵀ := by
    conv_lhs => rw [hS.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_tr]
    congr 2
  have hpinv : hermPinv hS = U * diagonal (fun i => (μ i)⁻¹) * Uᵀ := by
    unfold hermPinv; rw [star_eq_tr]
  have hμ : ∀ i, 0 ≤ μ i := (hM.add hN).eigenvalues_nonneg
  have hMt : Mᵀ = M := by
    have := hM.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  set s : n → ℝ := fun i => (Real.sqrt (μ i))⁻¹ with hs
  set r : n → ℝ := fun i => Real.sqrt (μ i) with hr
  set R : Matrix n n ℝ := diagonal s * Uᵀ with hR
  set F : Matrix n n ℝ := diagonal r * Uᵀ with hF
  set W : Matrix n n ℝ := R * M * Rᵀ with hW_def
  have hW : W.PosSemidef := by
    have := hM.mul_mul_conjTranspose_same R
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hRtR : Rᵀ * R = hermPinv hS := by
    rw [hpinv, hR, transpose_mul, transpose_transpose, diagonal_transpose]
    have : U * diagonal s * (diagonal s * Uᵀ) = U * (diagonal s * diagonal s) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, diagonal_mul_diagonal]
    congr 3
    ext i
    simp only [s]
    rw [← mul_inv, Real.mul_self_sqrt (hμ i)]
  have htrW : W.trace = (hermPinv hS * M).trace := by
    rw [hW_def, trace_mul_cycle, ← hRtR]
  have hRtF : Rᵀ * F = U * diagonal (fun i => s i * r i) * Uᵀ := by
    rw [hR, hF, transpose_mul, transpose_transpose, diagonal_transpose, ← diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
  have hFtF : Fᵀ * F = M + N := by
    rw [hspec, hF, transpose_mul, transpose_transpose, diagonal_transpose]
    have : U * diagonal r * (diagonal r * Uᵀ) = U * (diagonal r * diagonal r) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, diagonal_mul_diagonal]
    congr 3
    ext i
    exact Real.mul_self_sqrt (hμ i)
  have hSP : (M + N) * (Rᵀ * F) = M + N := by
    rw [hRtF, hspec]
    have : U * diagonal μ * Uᵀ * (U * diagonal (fun i => s i * r i) * Uᵀ) =
        U * (diagonal μ * (Uᵀ * U) * diagonal (fun i => s i * r i)) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, hUU', Matrix.mul_one, diagonal_mul_diagonal]
    congr 3
    ext i
    simp only [s, r]
    rcases (hμ i).lt_or_eq with h | h
    · have : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      field_simp
    · rw [← h]; simp
  clear_value W R F
  -- the quadratic identities
  have hquadW : ∀ x : n → ℝ, (F *ᵥ x) ⬝ᵥ (W *ᵥ (F *ᵥ x)) = x ⬝ᵥ (M *ᵥ x) := by
    intro x
    have h1 : (F *ᵥ x) ⬝ᵥ (W *ᵥ (F *ᵥ x)) = ((Rᵀ * F) *ᵥ x) ⬝ᵥ (M *ᵥ ((Rᵀ * F) *ᵥ x)) := by
      rw [quad_conj, quad_conj, hW_def, transpose_mul Rᵀ F, transpose_transpose]
      congr 2
      simp only [Matrix.mul_assoc]
    rw [h1]
    set P := Rᵀ * F
    set v := x - P *ᵥ x
    have hSv : (M + N) *ᵥ v = 0 := by
      simp only [v, mulVec_sub, mulVec_mulVec, hSP, sub_self]
    have hvMv : v ⬝ᵥ (M *ᵥ v) = 0 := by
      have h0 : v ⬝ᵥ (M *ᵥ v) + v ⬝ᵥ (N *ᵥ v) = 0 := by
        rw [← dotProduct_add, ← add_mulVec, hSv, dotProduct_zero]
      have a1 : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by simpa using hM.dotProduct_mulVec_nonneg v
      have a2 : 0 ≤ v ⬝ᵥ (N *ᵥ v) := by simpa using hN.dotProduct_mulVec_nonneg v
      linarith
    have hMv := psd_mulVec_eq_zero hM hvMv
    have hPx : P *ᵥ x = x - v := by simp [v]
    have hvx : v ⬝ᵥ (M *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hMt, hMv, zero_dotProduct]
    rw [hPx, mulVec_sub, hMv, sub_zero, sub_dotProduct, hvx, sub_zero]
  have hquadF : ∀ x : n → ℝ, (F *ᵥ x) ⬝ᵥ (F *ᵥ x) = x ⬝ᵥ ((M + N) *ᵥ x) := by
    intro x
    have := quad_conj F 1 x
    simp only [Matrix.mul_one, one_mulVec, hFtF] at this; exact this
  -- subspaces
  set V := LinearMap.range (RHLinalg.hermPosPart hD).mulVecLin with hV
  have hVpos : RHLinalg.PosDefOn (M - N) V := RHLinalg.posDefOn_range_hermPosPart hD
  have hk : RHLinalg.posIndex hD = Module.finrank ℝ V := posIndex_eq_finrank hD
  set φ := F.mulVecLin
  have hinj : ∀ x ∈ V, F *ᵥ x = 0 → x = 0 := by
    intro x hx h0
    by_contra hne
    have h1 := hVpos x hx hne
    rw [hermForm_real, sub_mulVec, dotProduct_sub] at h1
    have h2 := hquadF x
    rw [h0, zero_dotProduct, add_mulVec, dotProduct_add] at h2
    have a2 : 0 ≤ x ⬝ᵥ (N *ᵥ x) := by simpa using hN.dotProduct_mulVec_nonneg x
    linarith
  set W' : Matrix n n ℝ := W - (1 / 2 : ℝ) • (1 : Matrix n n ℝ) with hW'_def
  have hhalf : ((1 / 2 : ℝ) • (1 : Matrix n n ℝ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
  have hW'h : W'.IsHermitian := hW.isHermitian.sub hhalf
  have hpos' : RHLinalg.PosDefOn W' (V.map φ) := by
    intro z hz hz0
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    have hx0 : x ≠ 0 := by rintro rfl; exact hz0 (by simp [φ])
    have h1 := hVpos x hx hx0
    rw [hermForm_real, sub_mulVec, dotProduct_sub] at h1
    rw [hermForm_real]
    change 0 < (F *ᵥ x) ⬝ᵥ (W' *ᵥ (F *ᵥ x))
    rw [hW'_def, sub_mulVec, dotProduct_sub, hquadW, smul_mulVec, one_mulVec, dotProduct_smul,
      hquadF, add_mulVec, dotProduct_add, smul_eq_mul]
    linarith
  have hfin : Module.finrank ℝ (V.map φ) = Module.finrank ℝ V := by
    have hdi : Function.Injective (φ.domRestrict V) := by
      intro a b hab
      have : F *ᵥ ((a : n → ℝ) - b) = 0 := by
        have := hab
        simp only [LinearMap.domRestrict_apply, φ, mulVecLin_apply] at this
        rw [mulVec_sub, this, sub_self]
      have := hinj _ (V.sub_mem a.2 b.2) this
      exact Subtype.ext (sub_eq_zero.mp this)
    rw [← LinearMap.finrank_range_of_inj hdi, LinearMap.range_domRestrict]
  have hk2 : RHLinalg.posIndex hD ≤ RHLinalg.posIndex hW'h := by
    rw [hk, ← hfin]; exact RHLinalg.finrank_le_posIndex_of_posDefOn hW'h hpos'
  -- eigenvalue count
  set ν := hW'h.eigenvalues
  have hν : ∀ j, -(1 / 2 : ℝ) ≤ ν j := by
    intro j
    have e := hW'h.eigenvalues_eq j
    set v : n → ℝ := ⇑(hW'h.eigenvectorBasis j)
    have hvv : v ⬝ᵥ v = 1 := by
      have h1 := hW'h.eigenvectorBasis.orthonormal.1 j
      have h2 : inner ℝ (hW'h.eigenvectorBasis j) (hW'h.eigenvectorBasis j) = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, h1]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
      simpa [v, dotProduct_comm] using h2
    have hWv : 0 ≤ v ⬝ᵥ (W *ᵥ v) := by simpa using hW.dotProduct_mulVec_nonneg v
    have : ν j = v ⬝ᵥ (W *ᵥ v) - 1 / 2 := by
      rw [show ν j = hW'h.eigenvalues j from rfl, e]
      simp only [star_trivial, RCLike.re_to_real, hW'_def, sub_mulVec, dotProduct_sub,
        smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hvv]
      ring
    linarith
  have htr' : W.trace = ∑ j, (ν j + 1 / 2) := by
    have h := hW'h.trace_eq_sum_eigenvalues
    have : W'.trace = W.trace - (1 / 2) * Fintype.card n := by
      simp [hW'_def, trace_sub, trace_smul, trace_one]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
    simp only [RCLike.ofReal_real_eq_id, id] at h
    rw [this] at h
    simp only [nsmul_eq_mul]
    linarith
  have hcount : (RHLinalg.posIndex hW'h : ℝ) ≤ 2 * W.trace := by
    rw [htr']
    unfold RHLinalg.posIndex
    rw [Finset.mul_sum]
    calc ((Finset.univ.filter fun i => 0 < hW'h.eigenvalues i).card : ℝ)
        = ∑ j, (if 0 < ν j then (1 : ℝ) else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one]
      _ ≤ ∑ j, 2 * (ν j + 1 / 2) := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs with h
          · linarith
          · linarith [hν j]
  calc (RHLinalg.posIndex hD : ℝ) ≤ RHLinalg.posIndex hW'h := by exact_mod_cast hk2
    _ ≤ 2 * W.trace := hcount
    _ = 2 * (hermPinv hS * M).trace := by rw [htrW]

end WeightedSpectralSketch.LowerBound.INRAux

open Matrix

namespace WeightedSpectralSketch.LowerBound.INRAux

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}

/-- outer product of the column `a_z` (zero on the diagonal). -/
noncomputable def O' (A : Matrix (Fin N) (EdgeSlot V) ℝ) (z : Sym2 V) : Matrix (Fin N) (Fin N) ℝ :=
  vecMulVec (colS A z) (colS A z)

lemma O'_diag (A : Matrix (Fin N) (EdgeSlot V) ℝ) (a : V) : O' A s(a, a) = 0 := by
  have : colS A s(a, a) = 0 := by simp [colS]
  simp [O', this]

lemma hermPinv_congr {n : Type*} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℝ} (h : X = Y)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : hermPinv hX = hermPinv hY := by
  subst h; rfl

lemma dbl {M : Type*} [AddCommMonoid M] (g : Sym2 V → M) (hg : ∀ a, g s(a, a) = 0)
    (s : Finset V) : ∑ u ∈ s, ∑ w ∈ s, g s(u, w) = 2 • ∑ z ∈ s.sym2, g z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sym2_cons, Finset.sum_disjUnion, Finset.sum_map]
    simp only [Finset.sum_cons, Sym2.mkEmbedding_apply, hg, zero_add]
    have hsw : ∀ u, g s(u, a) = g s(a, u) := fun u => by rw [Sym2.eq_swap]
    simp only [hsw, Finset.sum_add_distrib, ih, smul_add, two_smul]
    abel

lemma sym2_erase_split {M : Type*} [AddCommMonoid M] (g : Sym2 V → M) (hg : ∀ a, g s(a, a) = 0)
    (C' : Finset V) {u : V} (hu : u ∈ C') :
    ∑ z ∈ C'.sym2, g z = ∑ w ∈ C'.erase u, g s(u, w) + ∑ z ∈ (C'.erase u).sym2, g z := by
  have hC : C' = (C'.erase u).cons u (Finset.notMem_erase u C') := by
    rw [Finset.cons_eq_insert, Finset.insert_erase hu]
  conv_lhs => rw [hC]
  rw [Finset.sym2_cons, Finset.sum_disjUnion, Finset.sum_map]
  simp only [Finset.sum_cons, Sym2.mkEmbedding_apply, hg, zero_add]

lemma anchor_gram (A : Matrix (Fin N) (EdgeSlot V) ℝ) (C : Finset V) :
    anchorMat A C * (anchorMat A C)ᴴ = ∑ z ∈ C.sym2, O' A z := by
  classical
  ext r r'
  simp only [mul_apply, conjTranspose_apply, star_trivial, anchorMat, of_apply, O',
    Matrix.sum_apply, vecMulVec_apply]
  have hzero : ∀ z ∈ C.sym2, colS A z r * colS A z r' ≠ 0 → ¬ z.IsDiag := by
    intro z _ hz hd; apply hz; simp [colS, hd]
  rw [← Finset.sum_filter_of_ne hzero,
    ← Finset.sum_coe_sort (C.sym2.filter fun z => ¬ z.IsDiag)]
  have hm : ∀ z ∈ C.sym2.filter (fun z => ¬ z.IsDiag), z ∈ C.sym2 ∧ ¬ z.IsDiag :=
    fun z hz => Finset.mem_filter.mp hz
  have hm' : ∀ z : Sym2 V, z ∈ C.sym2 → ¬ z.IsDiag → z ∈ C.sym2.filter (fun z => ¬ z.IsDiag) :=
    fun z h1 h2 => Finset.mem_filter.mpr ⟨h1, h2⟩
  refine Fintype.sum_equiv
    { toFun := fun k => ⟨k.1.1, hm' _ (Finset.mem_sym2_iff.mpr k.2) k.1.2⟩
      invFun := fun z => (⟨⟨z.1, (hm z.1 z.2).2⟩, fun u hu =>
            Finset.mem_sym2_iff.mp (hm z.1 z.2).1 u hu⟩ : anchorEdges C)
      left_inv := fun k => rfl
      right_inv := fun z => rfl } _ _ ?_
  intro k
  simp [colS, k.1.2]

lemma star_gram (A : Matrix (Fin N) (EdgeSlot V) ℝ) (C : Finset V) (v : V) :
    starMat A C v * (starMat A C v)ᴴ = ∑ w ∈ C, O' A s(v, w) := by
  ext r r'
  simp only [mul_apply, conjTranspose_apply, star_trivial, starMat, of_apply, O',
    Matrix.sum_apply, vecMulVec_apply]
  rw [← Finset.sum_coe_sort C]

lemma trace_pinv_mul_self_le {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsHermitian) :
    (hermPinv hS * S).trace ≤ N := by
  set U : Matrix (Fin N) (Fin N) ℝ := (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hUU' : Uᵀ * U = 1 := by rw [← star_eq_tr]; exact Unitary.coe_star_mul_self _
  have hspec : S = U * diagonal hS.eigenvalues * Uᵀ := by
    conv_lhs => rw [hS.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_tr]
    congr 2
  have hpinv : hermPinv hS = U * diagonal (fun i => (hS.eigenvalues i)⁻¹) * Uᵀ := by
    unfold hermPinv; rw [star_eq_tr]
  have : hermPinv hS * S = U * diagonal (fun i => (hS.eigenvalues i)⁻¹ * hS.eigenvalues i) * Uᵀ := by
    have h1 : hermPinv hS * S = U * diagonal (fun i => (hS.eigenvalues i)⁻¹) * Uᵀ *
        (U * diagonal hS.eigenvalues * Uᵀ) := by
      rw [hpinv]; exact congrArg _ hspec
    rw [h1]
    have e : U * diagonal (fun i => (hS.eigenvalues i)⁻¹) * Uᵀ * (U * diagonal hS.eigenvalues * Uᵀ) =
        U * (diagonal (fun i => (hS.eigenvalues i)⁻¹) * (Uᵀ * U) * diagonal hS.eigenvalues) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [e, hUU', Matrix.mul_one, diagonal_mul_diagonal]
  rw [this, trace_mul_cycle, hUU', Matrix.one_mul, trace_diagonal]
  calc ∑ i, (hS.eigenvalues i)⁻¹ * hS.eigenvalues i ≤ ∑ _i : Fin N, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        by_cases h : hS.eigenvalues i = 0
        · simp [h]
        · rw [inv_mul_cancel₀ h]
    _ = N := by simp

/-- Per enlarged anchor `C'`: `∑_{u ∈ C'} k_u(C' ∖ {u}) ≤ 4N`. -/
theorem sum_kDim_le (A : Matrix (Fin N) (EdgeSlot V) ℝ) (C' : Finset V) :
    (∑ u ∈ C', (kDim A (C'.erase u) u : ℝ)) ≤ 4 * N := by
  set S := anchorMat A C' * (anchorMat A C')ᴴ with hSdef
  have hS : S.IsHermitian := isHermitian_mul_conjTranspose_self _
  have hSsum : S = ∑ z ∈ C'.sym2, O' A z := anchor_gram A C'
  have hstep : ∀ u ∈ C', (kDim A (C'.erase u) u : ℝ) ≤
      2 * (hermPinv hS * (starMat A (C'.erase u) u * (starMat A (C'.erase u) u)ᴴ)).trace := by
    intro u hu
    have hM := posSemidef_self_mul_conjTranspose (starMat A (C'.erase u) u)
    have hN := posSemidef_self_mul_conjTranspose (anchorMat A (C'.erase u))
    have h66 := main66 _ _ hM hN
    have hsum : starMat A (C'.erase u) u * (starMat A (C'.erase u) u)ᴴ +
        anchorMat A (C'.erase u) * (anchorMat A (C'.erase u))ᴴ = S := by
      rw [star_gram, anchor_gram, hSsum, sym2_erase_split _ (O'_diag A) C' hu]
    rw [hermPinv_congr hsum _ hS] at h66
    exact h66
  have hMsum : ∑ u ∈ C', starMat A (C'.erase u) u * (starMat A (C'.erase u) u)ᴴ = (2 : ℝ) • S := by
    have : ∀ u ∈ C', starMat A (C'.erase u) u * (starMat A (C'.erase u) u)ᴴ =
        ∑ w ∈ C', O' A s(u, w) := by
      intro u hu
      rw [star_gram, ← Finset.add_sum_erase C' _ hu, O'_diag, zero_add]
    rw [Finset.sum_congr rfl this, dbl _ (O'_diag A), hSsum, two_smul, two_smul]
  calc (∑ u ∈ C', (kDim A (C'.erase u) u : ℝ))
      ≤ ∑ u ∈ C', 2 * (hermPinv hS * (starMat A (C'.erase u) u * (starMat A (C'.erase u) u)ᴴ)).trace :=
        Finset.sum_le_sum hstep
    _ = 2 * (hermPinv hS * ∑ u ∈ C', starMat A (C'.erase u) u * (starMat A (C'.erase u) u)ᴴ).trace := by
        rw [Matrix.mul_sum, trace_sum, Finset.mul_sum]
    _ = 4 * (hermPinv hS * S).trace := by
        rw [hMsum, Matrix.mul_smul, trace_smul, smul_eq_mul]; ring
    _ ≤ 4 * N := by linarith [trace_pinv_mul_self_le hS]

lemma double_count (g : Finset V → V → ℝ) (m : ℕ) :
    ∑ C ∈ Finset.powersetCard m (Finset.univ : Finset V), ∑ v ∈ Finset.univ.filter (· ∉ C), g C v =
      ∑ C' ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset V), ∑ u ∈ C', g (C'.erase u) u := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨C, v⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.subset_univ] at hp ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1], Finset.mem_insert_self _ _⟩
  · rintro ⟨C, u⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.subset_univ] at hp ⊢
    exact ⟨by rw [Finset.card_erase_of_mem hp.2, hp.1]; rfl, Finset.notMem_erase _ _⟩
  · rintro ⟨C, v⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [Finset.erase_insert hp.2]
  · rintro ⟨C, u⟩ hp
    simp only [Finset.mem_sigma] at hp
    simp [Finset.insert_erase hp.2]
  · rintro ⟨C, v⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [Finset.erase_insert hp.2]

theorem main65 {ℓ b : ℕ} (hV : Fintype.card V = 2 * (ℓ * b)) (A : Matrix (Fin N) (EdgeSlot V) ℝ) :
    (∑ C ∈ Finset.powersetCard (ℓ * b) (Finset.univ : Finset V), (KDim A C : ℝ)) /
        (Finset.powersetCard (ℓ * b) (Finset.univ : Finset V)).card ≤ 4 * N := by
  set m := ℓ * b
  have hK : ∀ C : Finset V, (KDim A C : ℝ) = ∑ v ∈ Finset.univ.filter (· ∉ C), (kDim A C v : ℝ) := by
    intro C; unfold KDim; push_cast; rfl
  simp_rw [hK]
  rw [double_count (fun C v => (kDim A C v : ℝ)) m]
  have hsum : ∑ C' ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset V),
      ∑ u ∈ C', (kDim A (C'.erase u) u : ℝ) ≤
      (Finset.powersetCard (m + 1) (Finset.univ : Finset V)).card * (4 * N) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun C' _ => sum_kDim_le A C')
  have hcard : ((Finset.powersetCard (m + 1) (Finset.univ : Finset V)).card : ℝ) ≤
      (Finset.powersetCard m (Finset.univ : Finset V)).card := by
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, hV]
    have := Nat.choose_le_middle (m + 1) (2 * m)
    rw [show 2 * m / 2 = m by omega] at this
    exact_mod_cast this
  have hpos : (0 : ℝ) < (Finset.powersetCard m (Finset.univ : Finset V)).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, hV]
    exact_mod_cast Nat.choose_pos (by omega)
  rw [div_le_iff₀ hpos]
  have h4N : (0 : ℝ) ≤ 4 * N := by positivity
  nlinarith

end WeightedSpectralSketch.LowerBound.INRAux

theorem solution {ℓ b : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 2 * (ℓ * b)) {N : ℕ} (A : Matrix (Fin N) (WeightedSpectralSketch.LowerBound.EdgeSlot V) ℝ) :
    (∑ C ∈ Finset.powersetCard (ℓ * b) (Finset.univ : Finset V),
        (WeightedSpectralSketch.LowerBound.KDim A C : ℝ)) /
        (Finset.powersetCard (ℓ * b) (Finset.univ : Finset V)).card ≤ 4 * N :=
  WeightedSpectralSketch.LowerBound.INRAux.main65 hV A
