-- Prove2me | solution 1 for QuarticGauss390.EigenBound.proposition_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:11:38.983214+00:00
-- url     : https://prove2.me/submissions/29881515-ef80-462d-a053-1108d0561b08

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_f5.hex_a3.Def_QuarticGauss390_EigenBound_Gaussian
import Definitions.hex_63.hex_13.Def_QuarticGauss390_EigenBound_Moments
import Definitions.hex_96.hex_03.Def_QuarticGauss390_EigenBound_MatrixNorms
import Theorems.hex_2e.hex_07.Thm_QuarticGauss390_EigenBound_lemma_3_2
import Theorems.hex_8a.hex_2b.Thm_QuarticGauss390_EigenBound_gaussian_isCompact
import Theorems.hex_d1.hex_c2.Thm_QuarticGauss390_EigenBound_vacuum_exists
import Theorems.hex_ce.hex_2d.Thm_QuarticGauss390_EigenBound_momentMatrix_eq_coefMatrix_quartic

open Matrix
open scoped ComplexOrder Pointwise

namespace QG390P33
open QuarticGauss390.EigenBound

instance instLCMat {ι : Type} [Fintype ι] : LocallyConvexSpace ℝ (Matrix ι ι ℝ) :=
  inferInstanceAs (LocallyConvexSpace ℝ (ι → ι → ℝ))

lemma c_anti {n : ℕ} (C : CAR n) {i j : Fin (2 * n)} (h : i ≠ j) :
    C.c i * C.c j = -(C.c j * C.c i) := by
  have := C.anticomm i j
  rw [if_neg h] at this
  exact eq_neg_of_add_eq_zero_left this

lemma moment_symm_of {n : ℕ} (C : CAR n) (X : Op n) (hX : X.IsHermitian) :
    (momentMatrix C X).IsSymm := by
  ext p r
  simp only [momentMatrix, transpose_apply, of_apply]
  have hq : ∀ s : Pair n, (qOp C s)ᴴ = qOp C s := by
    intro s
    unfold qOp
    rw [conjTranspose_smul, conjTranspose_mul, (C.herm _).eq, (C.herm _).eq,
      c_anti C (ne_of_lt s.2).symm]
    simp [Complex.conj_I]
  have : (X * qOp C r * qOp C p).trace = star ((X * qOp C p * qOp C r).trace) := by
    rw [← trace_conjTranspose]
    simp only [conjTranspose_mul, hq, hX.eq]
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [this]
  simp

lemma momentMatrix_sum_smul {n : ℕ} (C : CAR n) {κ : Type} (s : Finset κ) (a : κ → ℝ)
    (X : κ → Op n) :
    momentMatrix C (∑ k ∈ s, (a k : ℂ) • X k) = ∑ k ∈ s, a k • momentMatrix C (X k) := by
  ext p r
  simp only [momentMatrix, of_apply, Finset.sum_mul, trace_sum, Complex.re_sum, Matrix.sum_apply,
    smul_mul_assoc, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.smul_apply]

lemma momentMatrix_sub {n : ℕ} (C : CAR n) (X Y : Op n) :
    momentMatrix C (X - Y) = momentMatrix C X - momentMatrix C Y := by
  ext p r
  simp [momentMatrix, Matrix.sub_mul, trace_sub]

/-- the span of coefficient matrices of monomials -/
noncomputable def W {n : ℕ} (C : CAR n) : Submodule ℝ (Matrix (Pair n) (Pair n) ℝ) :=
  Submodule.span ℝ (Set.range fun S : ↥(Finset.powersetCard 4 (Finset.univ : Finset (Fin (2 * n))))
    => coefMatrix C (monomial C S.1))

lemma coef_mem_W {n : ℕ} (C : CAR n) (w : Finset (Fin (2 * n)) → ℝ) :
    coefMatrix C (quartic C w) ∈ W C := by
  have h1 : ((2 : ℂ) ^ n)⁻¹ • quartic C w =
      ∑ S ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin (2 * n))),
        (w S : ℂ) • (((2 : ℂ) ^ n)⁻¹ • monomial C S) := by
    unfold quartic
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [smul_comm]
  unfold coefMatrix
  rw [h1, momentMatrix_sum_smul]
  refine Submodule.sum_mem _ fun S hS => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨⟨S, hS⟩, rfl⟩

lemma finrank_W {n : ℕ} (C : CAR n) : Module.finrank ℝ (W C) ≤ (2 * n).choose 4 := by
  have := finrank_range_le_card (R := ℝ)
    (fun S : ↥(Finset.powersetCard 4 (Finset.univ : Finset (Fin (2 * n)))) =>
      coefMatrix C (monomial C S.1))
  simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    at this
  exact this

lemma diff_mem_W {n : ℕ} (C : CAR n) (g g' : Vec n) (hg : IsGaussian C g)
    (hg' : IsGaussian C g') :
    momentMatrix C (pureProj g) - momentMatrix C (pureProj g') ∈ W C := by
  rw [← momentMatrix_sub]
  have hH : (pureProj g - pureProj g').IsHermitian :=
    (posSemidef_vecMulVec_self_star g).1.sub (posSemidef_vecMulVec_self_star g').1
  have htr : (pureProj g - pureProj g').trace = 0 := by
    rw [trace_sub, pureProj, pureProj, trace_vecMulVec, trace_vecMulVec, dotProduct_comm,
      hg.1, dotProduct_comm, hg'.1, sub_self]
  rw [momentMatrix_eq_coefMatrix_quartic C _ hH htr]
  exact coef_mem_W C _

/-- quadratic form bounded by the operator norm -/
lemma qf_le {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ opNorm A * (x ⬝ᵥ x) := by
  set X : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have h1 := inner_toEuclideanCLM A X X
  have h2 := inner_toEuclideanCLM 1 X X
  simp only [X, map_one, ContinuousLinearMap.one_apply, one_mulVec] at h1 h2
  rw [real_inner_self_eq_norm_sq] at h2
  unfold opNorm
  rw [← h1, ← h2]
  calc |inner ℝ X (Matrix.toEuclideanCLM (𝕜 := ℝ) A X)|
      ≤ ‖X‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A X‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖X‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖X‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖X‖ ^ 2 := by ring

lemma psd_one_add_smul {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsSymm) (hnA : opNorm A ≤ 1) (σ : ℝ) (hσ : |σ| ≤ 1) :
    (1 + σ • A).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_smul, transpose_one, hA]
  · simp only [star_trivial, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have h1 := qf_le A x
    have h2 : 0 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h3 : |σ * (x ⬝ᵥ (A *ᵥ x))| ≤ x ⬝ᵥ x := by
      rw [abs_mul]
      calc |σ| * |x ⬝ᵥ (A *ᵥ x)| ≤ 1 * (opNorm A * (x ⬝ᵥ x)) :=
            mul_le_mul hσ h1 (abs_nonneg _) zero_le_one
        _ ≤ x ⬝ᵥ x := by nlinarith
    linarith [neg_abs_le (σ * (x ⬝ᵥ (A *ᵥ x)))]

lemma opNorm_smul' {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (A : Matrix ι ι ℝ) :
    opNorm (c • A) = |c| * opNorm A := by
  unfold opNorm
  rw [map_smul, norm_smul, Real.norm_eq_abs]

lemma opNorm_cont {ι : Type} [Fintype ι] [DecidableEq ι] :
    Continuous (fun A : Matrix ι ι ℝ => opNorm A) := by
  have := LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ)
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)).toAlgEquiv.toLinearEquiv.toLinearMap)
  exact continuous_norm.comp this

/-- the set of symmetric contractions -/
def Acal (ι : Type) [Fintype ι] [DecidableEq ι] : Set (Matrix ι ι ℝ) :=
  {A | A.IsSymm ∧ opNorm A ≤ 1}

lemma Acal_closed (ι : Type) [Fintype ι] [DecidableEq ι] : IsClosed (Acal ι) := by
  unfold Acal
  rw [Set.ofPred_and]
  refine IsClosed.inter ?_ (isClosed_le opNorm_cont continuous_const)
  exact isClosed_eq continuous_id.matrix_transpose continuous_id

lemma Acal_convex (ι : Type) [Fintype ι] [DecidableEq ι] : Convex ℝ (Acal ι) := by
  intro A hA B hB a b ha hb hab
  refine ⟨(hA.1.smul a).add (hB.1.smul b), ?_⟩
  unfold opNorm
  rw [map_add, map_smul, map_smul]
  calc ‖a • Matrix.toEuclideanCLM (𝕜 := ℝ) A + b • Matrix.toEuclideanCLM (𝕜 := ℝ) B‖
      ≤ ‖a • Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ + ‖b • Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ :=
        norm_add_le _ _
    _ = a * opNorm A + b * opNorm B := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl
    _ ≤ a * 1 + b * 1 := by
        gcongr
        · exact hA.2
        · exact hB.2
    _ = 1 := by rw [mul_one, mul_one, hab]

/-- a symmetric contraction achieving the nuclear norm -/
lemma exists_dual {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ)
    (hB : B.IsHermitian) : ∃ A ∈ Acal ι, (B * A).trace = nuclearNorm hB := by
  set U : Matrix ι ι ℝ := (hB.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have hUU : star U * U = 1 := (mem_unitaryGroup_iff').1 hB.eigenvectorUnitary.2
  have hUU' : U * star U = 1 := (mem_unitaryGroup_iff).1 hB.eigenvectorUnitary.2
  set s : ι → ℝ := fun i => if 0 ≤ hB.eigenvalues i then 1 else -1 with hs
  set S : Matrix ι ι ℝ := diagonal s
  have hSS : S * S = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; simp only [hs]; split_ifs <;> norm_num
  have hSstar : star S = S := by
    simp [S, star_eq_conjTranspose, diagonal_conjTranspose]
  set A := U * S * star U with hA
  have hAstar : star A = A := by
    rw [hA, star_mul, star_mul, star_star, hSstar, Matrix.mul_assoc]
  have hAA : star A * A = 1 := by
    rw [hAstar, hA]
    calc U * S * star U * (U * S * star U) = U * S * (star U * U) * S * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (S * S) * star U := by rw [hUU, Matrix.mul_one, Matrix.mul_assoc U S S]
      _ = 1 := by rw [hSS, Matrix.mul_one, hUU']
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · unfold IsSymm
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, hAstar]
  · unfold opNorm
    set T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) A
    have hT : star T * T = 1 := by
      simp only [T, ← map_star, ← map_mul, hAA, map_one]
    have h1 : ‖T‖ * ‖T‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, hT]
      exact ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg T]
  · have hspec := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hof : (RCLike.ofReal ∘ hB.eigenvalues : ι → ℝ) = hB.eigenvalues := by
      funext i; simp
    rw [hof, ← hU] at hspec
    have htr : (B * A).trace = (diagonal hB.eigenvalues * S).trace := by
      conv_lhs => rw [hspec]
      rw [hA]
      calc (U * diagonal hB.eigenvalues * star U * (U * S * star U)).trace
          = (U * (diagonal hB.eigenvalues * S * star U)).trace := by
            congr 1
            calc U * diagonal hB.eigenvalues * star U * (U * S * star U)
                = U * diagonal hB.eigenvalues * (star U * U) * S * star U := by
                  simp only [Matrix.mul_assoc]
              _ = U * (diagonal hB.eigenvalues * S * star U) := by
                  rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (diagonal hB.eigenvalues * S * (star U * U)).trace := by
            rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (diagonal hB.eigenvalues * S).trace := by rw [hUU, Matrix.mul_one]
    rw [htr, diagonal_mul_diagonal, trace_diagonal, nuclearNorm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hs]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]

/-- linear functional as trace pairing -/
lemma functional_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : StrongDual ℝ (Matrix ι ι ℝ)) (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    f M = -((Matrix.of fun p r => -(f (single p r 1) + f (single r p 1)) / 2) * M).trace := by
  have hf : f M = ∑ p, ∑ r, M p r * f (single p r 1) := by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    have : single p r (M p r) = M p r • single p r (1 : ℝ) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  rw [hf]
  simp only [trace, diag, mul_apply, of_apply]
  have hsw : ∑ p, ∑ r, M p r * f (single r p 1) = ∑ p, ∑ r, M p r * f (single p r 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    rw [hM.apply]
  have : ∑ p, ∑ r, -(f (single p r 1) + f (single r p 1)) / 2 * M r p =
      -(1/2) * (∑ p, ∑ r, M p r * f (single p r 1)) -
        (1/2) * (∑ p, ∑ r, M p r * f (single r p 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hM.apply]; ring
  rw [this, hsw]; ring

end QG390P33

open QuarticGauss390.EigenBound QG390P33 in
theorem solution {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (ρ : Op n) (hρ : IsDensity ρ) :
    ∃ (K : ℕ) (p : Fin K → ℝ) (g : Fin K → Vec n),
      K ≤ (2 * n).choose 4 + 1 ∧ (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
      (∀ k, IsGaussian C (g k)) ∧
      let ω : Op n := ∑ k, (p k : ℂ) • pureProj (g k)
      (momentMatrix C ρ -
          (momentMatrix C ω - (2 : ℝ) • (1 : Matrix (Pair n) (Pair n) ℝ))).PosSemidef ∧
      (momentMatrix C ω + (2 : ℝ) • (1 : Matrix (Pair n) (Pair n) ℝ) -
          momentMatrix C ρ).PosSemidef ∧
      opNorm (momentMatrix C ρ - momentMatrix C ω) ≤ 2 := by
  set N := (2 * n).choose 4 + 1 with hN
  set G : Set (Vec n) := {g | IsGaussian C g} with hGdef
  have hG : IsCompact G := gaussian_isCompact C
  obtain ⟨g0, hg0s, hg0⟩ := vacuum_exists C 1 (one_mem _)
  have hg0G : IsGaussian C g0 := ⟨hg0s, 1, one_mem _, hg0⟩
  set φ : Vec n → Matrix (Pair n) (Pair n) ℝ := fun g => momentMatrix C (pureProj g) with hφ
  have hφc : Continuous φ := by
    refine continuous_matrix fun p r => ?_
    simp only [hφ, momentMatrix, of_apply, pureProj]
    exact Complex.continuous_re.comp
      (((continuous_id.matrix_vecMulVec continuous_star).matrix_mul continuous_const).matrix_mul
        continuous_const).matrix_trace
  set Φ : (Fin N → ℝ) × (Fin N → Vec n) → Matrix (Pair n) (Pair n) ℝ :=
    fun x => ∑ i, x.1 i • φ (x.2 i) with hΦ
  have hΦc : Continuous Φ := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul (hφc.comp ((continuous_apply i).comp continuous_snd))
  set K0 := stdSimplex ℝ (Fin N) ×ˢ Set.pi Set.univ (fun _ : Fin N => G) with hK0
  set MG := Φ '' K0 with hMG
  have hMGc : IsCompact MG :=
    ((isCompact_stdSimplex ℝ (Fin N)).prod (isCompact_univ_pi fun _ => hG)).image hΦc
  -- Carathéodory: the convex hull is MG
  have hhull : convexHull ℝ (φ '' G) = MG := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, hai, hw0, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hne : Nonempty ι := by
        by_contra h
        rw [not_nonempty_iff] at h
        simp at hw1
      have hcpos : 0 < Fintype.card ι := Fintype.card_pos
      have hfr := hai.finrank_vectorSpan (n := Fintype.card ι - 1) (by omega)
      have hle : vectorSpan ℝ (Set.range z) ≤ W C := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        obtain ⟨ga, hga, rfl⟩ := hz ha
        obtain ⟨gb, hgb, rfl⟩ := hz hb
        show φ ga - φ gb ∈ W C
        exact diff_mem_W C ga gb hga hgb
      have hc : Fintype.card ι ≤ N := by
        have := (Submodule.finrank_mono hle).trans (finrank_W C)
        rw [hfr] at this
        omega
      let e : ι → Fin N := fun i => Fin.castLE hc (Fintype.equivFin ι i)
      have he : Function.Injective e := by
        intro a b hab
        exact (Fintype.equivFin ι).injective (Fin.castLE_injective hc hab)
      have hzG : ∀ i, ∃ g, g ∈ G ∧ φ g = z i := fun i => hz (Set.mem_range_self i)
      choose gs hgsG hgsz using hzG
      let w' : Fin N → ℝ := Function.extend e w 0
      let g' : Fin N → Vec n := Function.extend e gs (fun _ => g0)
      have hw'e : ∀ i, w' (e i) = w i := fun i => he.extend_apply _ _ i
      have hg'e : ∀ i, g' (e i) = gs i := fun i => he.extend_apply _ _ i
      have hoff : ∀ j, j ∉ Set.range e → w' j = 0 ∧ g' j = g0 := by
        intro j hj
        have hj' : ¬∃ a, e a = j := hj
        exact ⟨by simp only [w', Function.extend_apply' _ _ _ hj', Pi.zero_apply],
          by simp only [g', Function.extend_apply' _ _ _ hj']⟩
      refine ⟨(w', g'), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro j
        show 0 ≤ w' j
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj; rw [hw'e]; exact (hw0 i).le
        · rw [(hoff j hj).1]
      · show ∑ j, w' j = 1
        rw [← hw1]
        exact (Fintype.sum_of_injective e he w w' (fun j hj => (hoff j hj).1)
          (fun i => (hw'e i).symm)).symm
      · intro j _
        show g' j ∈ G
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj; rw [hg'e]; exact hgsG i
        · rw [(hoff j hj).2]; exact hg0G
      · show ∑ j, w' j • φ (g' j) = x
        rw [← hwz]
        refine (Fintype.sum_of_injective e he (fun i => w i • z i) _ ?_ ?_).symm
        · intro j hj; rw [(hoff j hj).1, zero_smul]
        · intro i; simp only [hw'e, hg'e, hgsz]
    · rintro _ ⟨⟨w, g⟩, ⟨⟨hw0, hw1⟩, hgG⟩, rfl⟩
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => hw0 i) hw1 fun i _ => ?_
      exact subset_convexHull ℝ _ ⟨g i, hgG i (Set.mem_univ _), rfl⟩
  have hMGconv : Convex ℝ MG := hhull ▸ convex_convexHull ℝ _
  set T := MG + (2 : ℝ) • Acal (Pair n) with hT
  have hTc : IsClosed T :=
    IsClosed.add_left_of_isCompact ((Acal_closed _).smul_of_ne_zero two_ne_zero) hMGc
  have hTconv : Convex ℝ T := hMGconv.add ((Acal_convex _).smul 2)
  have hMGsymm : ∀ M ∈ MG, M.IsSymm := by
    rw [← hhull]
    intro M hM
    have hcv : Convex ℝ {M : Matrix (Pair n) (Pair n) ℝ | M.IsSymm} := by
      intro A hA B hB a b _ _ _
      exact (IsSymm.smul hA a).add (IsSymm.smul hB b)
    refine convexHull_min ?_ hcv hM
    rintro _ ⟨g, _, rfl⟩
    exact moment_symm_of C _ (posSemidef_vecMulVec_self_star g).1
  have hρs : (momentMatrix C ρ).IsSymm := moment_symm_of C ρ hρ.1.1
  by_cases hmem : momentMatrix C ρ ∈ T
  · obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.1 hmem
    obtain ⟨A, hA, rfl⟩ := Set.mem_smul_set.1 hy
    obtain ⟨⟨w, g⟩, ⟨⟨hw0, hw1⟩, hgG⟩, rfl⟩ := hx
    refine ⟨N, w, g, le_refl _, hw0, hw1, fun k => hgG k (Set.mem_univ _), ?_⟩
    intro ω
    have hω : momentMatrix C ω = Φ (w, g) := by
      simp only [ω, hΦ, hφ]
      rw [momentMatrix_sum_smul]
    rw [hω, ← hxy]
    refine ⟨?_, ?_, ?_⟩
    · have : Φ (w, g) + (2 : ℝ) • A - (Φ (w, g) - (2 : ℝ) • 1) = (2 : ℝ) • (1 + (1 : ℝ) • A) := by
        rw [one_smul, smul_add]; abel
      rw [this]
      exact (psd_one_add_smul A hA.1 hA.2 1 (by norm_num)).smul (by norm_num)
    · have : Φ (w, g) + (2 : ℝ) • 1 - (Φ (w, g) + (2 : ℝ) • A) = (2 : ℝ) • (1 + (-1 : ℝ) • A) := by
        rw [neg_one_smul, smul_add, smul_neg]; abel
      rw [this]
      exact (psd_one_add_smul A hA.1 hA.2 (-1) (by norm_num)).smul (by norm_num)
    · rw [add_sub_cancel_left, opNorm_smul']
      have := hA.2
      rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
  · exfalso
    obtain ⟨f, u, hfx, hfT⟩ := geometric_hahn_banach_point_closed hTconv hTc hmem
    set B : Matrix (Pair n) (Pair n) ℝ :=
      Matrix.of fun p r => -(f (single p r 1) + f (single r p 1)) / 2 with hB
    have hBh : B.IsHermitian := by
      unfold IsHermitian
      rw [conjTranspose_eq_transpose_of_trivial]
      ext p r
      simp only [hB, transpose_apply, of_apply]
      ring
    obtain ⟨Astar, hAstar, hAtr⟩ := exists_dual B hBh
    have hgauss : ∀ g : Vec n, IsGaussian C g →
        (B * momentMatrix C (pureProj g)).trace < -u - 2 * nuclearNorm hBh := by
      intro g hg
      have hmemT : momentMatrix C (pureProj g) + (2 : ℝ) • Astar ∈ T := by
        refine Set.add_mem_add ?_ (Set.smul_mem_smul_set hAstar)
        rw [← hhull]
        exact subset_convexHull ℝ _ ⟨g, hg, rfl⟩
      have h1 := hfT _ hmemT
      have hsym : (momentMatrix C (pureProj g) + (2 : ℝ) • Astar).IsSymm :=
        (moment_symm_of C _ (posSemidef_vecMulVec_self_star g).1).add (hAstar.1.smul 2)
      rw [functional_eq f _ hsym, Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul,
        hAtr, smul_eq_mul] at h1
      linarith
    have h32 := lemma_3_2 hn C ρ hρ B hBh
    have hsup : sSup {e : ℝ | ∃ g : Vec n, IsGaussian C g ∧
        e = (B * momentMatrix C (pureProj g)).trace} ≤ -u - 2 * nuclearNorm hBh := by
      refine csSup_le ⟨_, g0, hg0G, rfl⟩ ?_
      rintro e ⟨g, hg, rfl⟩
      exact (hgauss g hg).le
    have hfx' := hfx
    rw [functional_eq f _ hρs] at hfx'
    linarith
