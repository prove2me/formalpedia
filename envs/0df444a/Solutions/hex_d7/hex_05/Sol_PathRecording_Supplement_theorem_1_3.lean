-- Prove2me | solution 1 for PathRecording.Supplement.theorem_1_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:11:36.310856+00:00
-- url     : https://prove2.me/submissions/7654843c-ae33-4516-b43a-fe11c93b0ef6

import Mathlib
import Definitions.hex_fb.hex_f5.Def_PathRecording_fourier
import Definitions.hex_55.hex_3e.Def_PathRecording_Supplement_matOracle
import Definitions.hex_a3.hex_11.Def_PathRecording_Supplement_DualData
import Theorems.hex_b1.hex_bb.Thm_PathRecording_lemma_3_8

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PathRecording PathRecording.Supplement
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace

universe u v

section ops

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

private lemma mp_inv : MeasurePreserving (fun g : G => g⁻¹) μ μ := by
  have hright : μ.IsMulRightInvariant := ⟨fun g => by
    have : IsProbabilityMeasure (Measure.map (· * g) μ) := ⟨by
      rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ]
      simp⟩
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ μ⟩
  have heq : μ.inv = μ := by
    have h := Measure.isMulInvariant_eq_smul_of_compactSpace μ.inv μ
    have h1 : μ.inv Set.univ = 1 := by
      rw [Measure.inv_apply, Set.inv_univ, measure_univ]
    rw [h] at h1
    have hc : Measure.haarScalarFactor μ.inv μ = 1 := by simpa using h1
    rw [h, hc, one_smul]
  exact ⟨measurable_inv, heq⟩

/-- Composition with inversion, `f ↦ f ∘ inv`. -/
private noncomputable def Iop : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun g : G => g⁻¹) (mp_inv μ)

/-- Pointwise complex conjugation. -/
private noncomputable def Cop : Lp ℂ 2 μ →SL[starRingEnd ℂ] Lp ℂ 2 μ :=
  ContinuousLinearMap.compLpL 2 μ ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv.toContinuousLinearMap)

private lemma Iop_ae (f : Lp ℂ 2 μ) : Iop μ f =ᵐ[μ] fun g => f g⁻¹ :=
  Lp.coeFn_compMeasurePreserving f (mp_inv μ)

private lemma Cop_ae (f : Lp ℂ 2 μ) : Cop μ f =ᵐ[μ] fun g => star (f g) := by
  have := ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ)
    ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv.toContinuousLinearMap) f
  filter_upwards [this] with g hg
  rw [Cop, hg]
  rfl

private lemma ae_comp_inv {f f' : G → ℂ} (h : f =ᵐ[μ] f') : (fun g => f g⁻¹) =ᵐ[μ] fun g => f' g⁻¹ :=
  (mp_inv μ).quasiMeasurePreserving.ae_eq_comp h


/-- `K f = conj ∘ f ∘ inv`. -/
private noncomputable def Kop : Lp ℂ 2 μ →SL[starRingEnd ℂ] Lp ℂ 2 μ :=
  (Cop μ).comp (Iop μ).toContinuousLinearMap

private lemma Kop_ae (f : Lp ℂ 2 μ) : Kop μ f =ᵐ[μ] fun g => star (f g⁻¹) := by
  have h1 := Cop_ae μ (Iop μ f)
  have h2 := ae_comp_inv μ (Iop_ae μ f)
  have h3 := Iop_ae μ f
  filter_upwards [h1, h3] with g hg1 hg3
  show Cop μ (Iop μ f) g = _
  rw [hg1, hg3]

private lemma Kop_Kop (f : Lp ℂ 2 μ) : Kop μ (Kop μ f) = f := by
  apply Lp.ext
  filter_upwards [Kop_ae μ (Kop μ f), ae_comp_inv μ (Kop_ae μ f)] with g h1 h2
  rw [h1, h2]
  simp

private lemma Cop_Cop (f : Lp ℂ 2 μ) : Cop μ (Cop μ f) = f := by
  apply Lp.ext
  filter_upwards [Cop_ae μ (Cop μ f), Cop_ae μ f] with g h1 h2
  rw [h1, h2]
  simp

private lemma tsum_of_invol {ι : Type*} (L : Lp ℂ 2 μ →SL[starRingEnd ℂ] Lp ℂ 2 μ)
    (hL : ∀ f, L (L f) = f) (f : ι → Lp ℂ 2 μ) : L (∑' i, f i) = ∑' i, L (f i) := by
  by_cases hs : Summable f
  · exact L.map_tsum hs
  · have hs' : ¬ Summable (fun i => L (f i)) := by
      intro h
      apply hs
      have := h.mapL L
      simpa [hL] using this
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs', map_zero]

end ops

section coeff

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-- The swap `|λ,X,Y⟩ ↦ |λ,Y,X⟩` as an equivalence. -/
private def swapE (Ĝ : GHat.{u, v} G) : Ĝ.TabIdx ≃ Ĝ.TabIdx where
  toFun b := ⟨b.1, (b.2.2, b.2.1)⟩
  invFun b := ⟨b.1, (b.2.2, b.2.1)⟩
  left_inv b := rfl
  right_inv b := rfl

private lemma urep_inv (Ĝ : GHat.{u, v} G) (a : Ĝ.Charge) (g : G) (i j : Fin (Ĝ.dim a)) :
    (Ĝ.urep a).mat g⁻¹ i j = star ((Ĝ.urep a).mat g j i) := by
  unfold UnitaryRep.mat
  rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star, Matrix.star_apply]

private lemma coeffFn_ae (Ĝ : GHat.{u, v} G) (b : Ĝ.TabIdx) :
    coeffFn μ Ĝ b =ᵐ[μ] fun g =>
      ((Real.sqrt (Ĝ.dim b.1 : ℝ) : ℝ) : ℂ) * (Ĝ.urep b.1).mat g b.2.2 b.2.1 :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ _

private lemma Kop_coeff (Ĝ : GHat.{u, v} G) (b : Ĝ.TabIdx) :
    Kop μ (coeffFn μ Ĝ b) = coeffFn μ Ĝ (swapE Ĝ b) := by
  apply Lp.ext
  filter_upwards [Kop_ae μ (coeffFn μ Ĝ b), ae_comp_inv μ (coeffFn_ae μ Ĝ b),
    coeffFn_ae μ Ĝ (swapE Ĝ b)] with g h1 h2 h3
  rw [h1, h2, h3]
  simp only [swapE, Equiv.coe_fn_mk, urep_inv, star_mul', star_star, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_conj]

private lemma coeff_orthonormal (Ĝ : GHat.{u, v} G) (b b' : Ĝ.TabIdx) :
    ⟪coeffFn μ Ĝ b, coeffFn μ Ĝ b'⟫_ℂ = if b = b' then 1 else 0 := by
  unfold coeffFn
  rw [ContinuousMap.inner_toLp]
  simp only [ContinuousMap.coe_mk]
  have h := PathRecording.lemma_3_8 μ Ĝ.dim Ĝ.urep (fun a => Ĝ.irrep a)
    (fun a a' hne => Ĝ.inequiv a a' hne) b.1 b'.1 b.2.1 b.2.2 b'.2.1 b'.2.2
  have e : ∀ g : G, ((Real.sqrt (Ĝ.dim b'.1 : ℝ) : ℝ) : ℂ) * (Ĝ.urep b'.1).mat g b'.2.2 b'.2.1 *
      (starRingEnd ℂ) (((Real.sqrt (Ĝ.dim b.1 : ℝ) : ℝ) : ℂ) * (Ĝ.urep b.1).mat g b.2.2 b.2.1) =
      (((Real.sqrt (Ĝ.dim b.1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (Ĝ.dim b'.1 : ℝ) : ℝ) : ℂ)) *
        (star ((Ĝ.urep b.1).mat g b.2.2 b.2.1) * (Ĝ.urep b'.1).mat g b'.2.2 b'.2.1) := by
    intro g
    rw [map_mul, Complex.conj_ofReal]
    simp only [RCLike.star_def]
    ring
  simp_rw [e]
  rw [integral_const_mul, h]
  by_cases hb : b = b'
  · subst hb; simp
  · rw [if_neg hb, if_neg]
    intro hc
    apply hb
    rcases b with ⟨m, Y1, Y2⟩
    rcases b' with ⟨m', Y1', Y2'⟩
    obtain ⟨h0, h1, h2⟩ := hc
    simp only at h0 h1 h2
    subst h0
    rw [Fin.ext h1, Fin.ext h2]

private lemma coeff_on (Ĝ : GHat.{u, v} G) : Orthonormal ℂ (coeffFn μ Ĝ) := by
  rw [orthonormal_iff_ite]
  exact coeff_orthonormal μ Ĝ

private lemma hasSum_fourierInv (Ĝ : GHat.{u, v} G) (w : Ĝ.TabIdx → ℂ) (hw : Memℓp w 2) :
    HasSum (fun b => w b • coeffFn μ Ĝ b) (fourierInv μ Ĝ w) := by
  have hs : Summable fun b => w b • coeffFn μ Ĝ b := by
    have := ((coeff_on μ Ĝ).orthogonalFamily).summable_iff_norm_sq_summable w
    simp only [LinearIsometry.toSpanSingleton_apply] at this
    rw [this]
    have h2 := hw.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa using h2
  exact hs.hasSum

end coeff

section partA

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

private lemma Kop_fourierInv (Ĝ : GHat.{u, v} G) (w : Ĝ.TabIdx → ℂ) :
    Kop μ (fourierInv μ Ĝ w) = fourierInv μ Ĝ (conjTab (swapTab w)) := by
  unfold fourierInv
  rw [tsum_of_invol μ (Kop μ) (Kop_Kop μ)]
  simp_rw [ContinuousLinearMap.map_smulₛₗ, Kop_coeff]
  rw [← (swapE Ĝ).tsum_eq (fun b' => conjTab (swapTab w) b' • coeffFn μ Ĝ b')]
  rfl

private lemma rep_inv {N : ℕ} (ρ : UnitaryRep G N) (g : G) (i j : Fin N) :
    ρ.mat g⁻¹ i j = star (ρ.mat g j i) := by
  unfold UnitaryRep.mat
  rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star, Matrix.star_apply]

private lemma entry_ae {N : ℕ} (ρ : UnitaryRep G N) (y x : Fin N) :
    entryLinf μ ρ y x =ᵐ[μ] fun g => ρ.mat g y x :=
  ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ _

private lemma entry'_ae {n : Type*} (M : C(G, Matrix n n ℂ)) (y x : n) :
    entryLinf' μ M y x =ᵐ[μ] fun g => M g y x :=
  ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ _

private lemma Kop_smul_entry {N : ℕ} (ρ : UnitaryRep G N) (y x : Fin N) (f : Lp ℂ 2 μ) :
    Kop μ (entryLinf μ ρ y x • f : Lp ℂ 2 μ) =
      (entryLinf' μ (transposeMap ρ) y x • Kop μ f : Lp ℂ 2 μ) := by
  apply Lp.ext
  filter_upwards [Kop_ae μ (entryLinf μ ρ y x • f : Lp ℂ 2 μ),
    ae_comp_inv μ (Lp.coeFn_lpSMul (r := 2) (entryLinf μ ρ y x) f),
    ae_comp_inv μ (entry_ae μ ρ y x),
    Lp.coeFn_lpSMul (r := 2) (entryLinf' μ (transposeMap ρ) y x) (Kop μ f),
    entry'_ae μ (transposeMap ρ) y x, Kop_ae μ f] with g h1 h2 h3 h4 h5 h6
  rw [h1, h2, h4]
  simp only [Pi.smul_apply', smul_eq_mul]
  rw [h3, h5, h6]
  simp only [transposeMap, ContinuousMap.coe_mk, Matrix.transpose_apply, rep_inv, star_mul',
    star_star]

private lemma Kop_oracle {N : ℕ} (ρ : UnitaryRep G N) (φ : Fin N → Lp ℂ 2 μ) (y : Fin N) :
    Kop μ (PathRecording.oracle μ ρ φ y) =
      matOracle μ (transposeMap ρ) (fun x => Kop μ (φ x)) y := by
  unfold PathRecording.oracle matOracle
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Kop_smul_entry μ ρ y x (φ x)

end partA

section dual

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

private lemma dim_dual {Ĝ : GHat.{u, v} G} (D : DualData Ĝ) (a : Ĝ.Charge) :
    Ĝ.dim (D.dual a) = Ĝ.dim a := by
  have h1 := congrArg Matrix.trace (D.J_mul_conjTranspose a)
  rw [Matrix.trace_mul_comm, D.conjTranspose_mul_J a, Matrix.trace_one, Matrix.trace_one] at h1
  simpa using h1

private lemma map_star_mul {m n k : Type*} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply, star_sum, star_mul']

private lemma dual_inj {Ĝ : GHat.{u, v} G} (D : DualData Ĝ) {a a' : Ĝ.Charge}
    (h : D.dual a = D.dual a') : a = a' := by
  by_contra hne
  apply Ĝ.inequiv a a' hne
  -- intertwiner
  have hJa : ∀ g : G, ((Ĝ.urep a).mat g).map star =
      D.J a * (Ĝ.urep (D.dual a)).mat g * (D.J a)ᴴ := D.conj_rep a
  have hJa' : ∀ g : G, ((Ĝ.urep a').mat g).map star =
      D.J a' * (Ĝ.urep (D.dual a')).mat g * (D.J a')ᴴ := D.conj_rep a'
  -- transport J a to the label `dual a'`
  obtain ⟨Ja, hJa1, hJa2, hrep⟩ : ∃ Ja : Matrix (Fin (Ĝ.dim a)) (Fin (Ĝ.dim (D.dual a'))) ℂ,
      Ja * Jaᴴ = 1 ∧ Jaᴴ * Ja = 1 ∧
      ∀ g : G, ((Ĝ.urep a).mat g).map star = Ja * (Ĝ.urep (D.dual a')).mat g * Jaᴴ := by
    rw [← h]
    exact ⟨D.J a, D.J_mul_conjTranspose a, D.conjTranspose_mul_J a, hJa⟩
  set Jb := D.J a'
  have hJb1 : Jb * Jbᴴ = 1 := D.J_mul_conjTranspose a'
  have hJb2 : Jbᴴ * Jb = 1 := D.conjTranspose_mul_J a'
  refine ⟨(Ja * Jbᴴ).map star, (Jb * Jaᴴ).map star, ?_, ?_, ?_⟩
  · rw [← map_star_mul]
    have : Ja * Jbᴴ * (Jb * Jaᴴ) = 1 := by
      calc Ja * Jbᴴ * (Jb * Jaᴴ) = Ja * (Jbᴴ * Jb) * Jaᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hJb2, Matrix.mul_one, hJa1]
    rw [this]
    simp
  · rw [← map_star_mul]
    have : Jb * Jaᴴ * (Ja * Jbᴴ) = 1 := by
      calc Jb * Jaᴴ * (Ja * Jbᴴ) = Jb * (Jaᴴ * Ja) * Jbᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hJa2, Matrix.mul_one, hJb1]
    rw [this]
    simp
  · intro g
    -- ρ_a X = X ρ_a' with X = conj(Ja Jb†); take conj of: conj ρ_a · Ja Jb† = Ja Jb† · conj ρ_a'
    have key : ((Ĝ.urep a).mat g).map star * (Ja * Jbᴴ) =
        (Ja * Jbᴴ) * ((Ĝ.urep a').mat g).map star := by
      rw [hrep g, hJa' g]
      calc Ja * (Ĝ.urep (D.dual a')).mat g * Jaᴴ * (Ja * Jbᴴ)
          = Ja * (Ĝ.urep (D.dual a')).mat g * (Jaᴴ * Ja) * Jbᴴ := by simp only [Matrix.mul_assoc]
        _ = Ja * (Ĝ.urep (D.dual a')).mat g * Jbᴴ := by rw [hJa2, Matrix.mul_one]
        _ = Ja * Jbᴴ * (Jb * (Ĝ.urep (D.dual a')).mat g * Jbᴴ) := by
            calc Ja * (Ĝ.urep (D.dual a')).mat g * Jbᴴ
                = Ja * (Jbᴴ * Jb) * (Ĝ.urep (D.dual a')).mat g * Jbᴴ := by rw [hJb2, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
    have := congrArg (fun M => M.map star) key
    simp only [map_star_mul] at this
    have e1 : (((Ĝ.urep a).mat g).map star).map star = (Ĝ.urep a).mat g := by
      ext i j; simp
    have e2 : (((Ĝ.urep a').mat g).map star).map star = (Ĝ.urep a').mat g := by
      ext i j; simp
    rw [e1, e2] at this
    rw [map_star_mul]
    exact this

end dual

section clemma

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

private lemma Cop_coeff {Ĝ : GHat.{u, v} G} (D : DualData Ĝ) (b : Ĝ.TabIdx) :
    Cop μ (coeffFn μ Ĝ b) = ∑ X' : Fin (Ĝ.dim (D.dual b.1)), ∑ Y' : Fin (Ĝ.dim (D.dual b.1)),
      (star (D.J b.1 b.2.1 X') * D.J b.1 b.2.2 Y') •
        coeffFn μ Ĝ (⟨D.dual b.1, (X', Y')⟩ : Ĝ.TabIdx) := by
  have hR : (∑ X' : Fin (Ĝ.dim (D.dual b.1)), ∑ Y' : Fin (Ĝ.dim (D.dual b.1)),
      (star (D.J b.1 b.2.1 X') * D.J b.1 b.2.2 Y') •
        coeffFn μ Ĝ (⟨D.dual b.1, (X', Y')⟩ : Ĝ.TabIdx)) =
      ContinuousMap.toLp 2 μ ℂ (∑ X' : Fin (Ĝ.dim (D.dual b.1)), ∑ Y' : Fin (Ĝ.dim (D.dual b.1)),
        (star (D.J b.1 b.2.1 X') * D.J b.1 b.2.2 Y') •
          (⟨fun g => ((Real.sqrt (Ĝ.dim (D.dual b.1) : ℝ) : ℝ) : ℂ) *
            (Ĝ.urep (D.dual b.1)).mat g Y' X',
            continuous_const.mul ((Ĝ.urep (D.dual b.1)).continuous_mat_apply Y' X')⟩ : C(G, ℂ))) := by
    simp only [map_sum, map_smul]
    rfl
  rw [hR]
  apply Lp.ext
  filter_upwards [Cop_ae μ (coeffFn μ Ĝ b), coeffFn_ae μ Ĝ b,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (∑ X' : Fin (Ĝ.dim (D.dual b.1)),
      ∑ Y' : Fin (Ĝ.dim (D.dual b.1)), (star (D.J b.1 b.2.1 X') * D.J b.1 b.2.2 Y') •
        (⟨fun g => ((Real.sqrt (Ĝ.dim (D.dual b.1) : ℝ) : ℝ) : ℂ) *
          (Ĝ.urep (D.dual b.1)).mat g Y' X',
          continuous_const.mul ((Ĝ.urep (D.dual b.1)).continuous_mat_apply Y' X')⟩ : C(G, ℂ)))]
    with g h1 h2 h3
  rw [h1, h2, h3]
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
    smul_eq_mul, ContinuousMap.coe_mk]
  have hc := congrFun (congrFun (D.conj_rep b.1 g) b.2.2) b.2.1
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at hc
  have hsq : ((Real.sqrt (Ĝ.dim (D.dual b.1) : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt (Ĝ.dim b.1 : ℝ) : ℝ) : ℂ) := by rw [dim_dual D b.1]
  rw [star_mul', hc, hsq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun X' _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y' _ => ?_
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring


private lemma dualMap_at {Ĝ : GHat.{u, v} G} (D : DualData Ĝ) (w : Ĝ.TabIdx → ℂ) (a : Ĝ.Charge)
    (X' Y' : Fin (Ĝ.dim (D.dual a))) :
    dualMap D w ⟨D.dual a, (X', Y')⟩ =
      ∑ X : Fin (Ĝ.dim a), ∑ Y : Fin (Ĝ.dim a),
        w ⟨a, (X, Y)⟩ * (star (D.J a X X') * D.J a Y Y') := by
  unfold dualMap
  rw [tsum_eq_sum (s := Finset.univ.image (fun p => (⟨a, p⟩ : Ĝ.TabIdx)))]
  · rw [Finset.sum_image (fun p _ q _ h => sigma_mk_injective h), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
    unfold dualKernel
    rw [dif_pos rfl]
    simp
  · intro b hb
    have hne : b.1 ≠ a := by
      intro h
      apply hb
      rw [Finset.mem_image]
      obtain ⟨b1, b2⟩ := b
      simp only at h
      subst h
      exact ⟨b2, Finset.mem_univ _, rfl⟩
    unfold dualKernel
    rw [dif_neg (fun h => hne (dual_inj D h))]
    simp

private lemma dual_inj_fun {Ĝ : GHat.{u, v} G} (D : DualData Ĝ) : Function.Injective D.dual :=
  fun _ _ h => dual_inj D h

private lemma dualMap_off {Ĝ : GHat.{u, v} G} (D : DualData Ĝ) (w : Ĝ.TabIdx → ℂ)
    (b' : Ĝ.TabIdx) (hb' : ∀ a, D.dual a ≠ b'.1) : dualMap D w b' = 0 := by
  unfold dualMap
  have : ∀ b : Ĝ.TabIdx, w b * dualKernel D b b' = 0 := by
    intro b
    unfold dualKernel
    rw [dif_neg (hb' b.1)]
    simp
  simp [this]

private lemma sum4_comm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (F : α → β → γ → δ → M) :
    ∑ x, ∑ y, ∑ x', ∑ y', F x y x' y' = ∑ x', ∑ y', ∑ x, ∑ y, F x y x' y' := by
  calc ∑ x, ∑ y, ∑ x', ∑ y', F x y x' y' = ∑ x, ∑ x', ∑ y, ∑ y', F x y x' y' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x', ∑ x, ∑ y, ∑ y', F x y x' y' := Finset.sum_comm
    _ = ∑ x', ∑ x, ∑ y', ∑ y, F x y x' y' :=
        Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x', ∑ y', ∑ x, ∑ y, F x y x' y' := Finset.sum_congr rfl fun x' _ => Finset.sum_comm

private lemma Cop_block {Ĝ : GHat.{u, v} G} (D : DualData Ĝ) (w : Ĝ.TabIdx → ℂ) (a : Ĝ.Charge) :
    Cop μ (∑ p : Fin (Ĝ.dim a) × Fin (Ĝ.dim a), w ⟨a, p⟩ • coeffFn μ Ĝ ⟨a, p⟩) =
      ∑ X' : Fin (Ĝ.dim (D.dual a)), ∑ Y' : Fin (Ĝ.dim (D.dual a)),
        dualMap D (conjTab w) ⟨D.dual a, (X', Y')⟩ • coeffFn μ Ĝ ⟨D.dual a, (X', Y')⟩ := by
  rw [map_sum]
  simp_rw [ContinuousLinearMap.map_smulₛₗ]
  simp only [Cop_coeff μ D, Finset.smul_sum, smul_smul, dualMap_at D, conjTab, Finset.sum_smul]
  rw [Fintype.sum_prod_type]
  simp only []
  exact sum4_comm _


private lemma Cop_norm (f : Lp ℂ 2 μ) : ‖Cop μ f‖ = ‖f‖ := by
  have h : ⟪Cop μ f, Cop μ f⟫_ℂ = ⟪f, f⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Cop_ae μ f] with g hg
    rw [hg]
    simp only [RCLike.inner_apply, RCLike.star_def, Complex.conj_conj]
    ring
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖Cop μ f‖ ^ 2 = ‖f‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

private lemma block_on (Ĝ : GHat.{u, v} G) (l : Ĝ.Charge) :
    Orthonormal ℂ (fun p : Fin (Ĝ.dim l) × Fin (Ĝ.dim l) => coeffFn μ Ĝ ⟨l, p⟩) :=
  (coeff_on μ Ĝ).comp _ sigma_mk_injective

private lemma parseval {ι : Type*} [Fintype ι] (e : ι → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (u : ι → ℂ) : ‖∑ i, u i • e i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  have h := he.inner_sum u u Finset.univ
  rw [@norm_sq_eq_re_inner ℂ, h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.conj_mul]
  norm_cast


private lemma Cop_fourierInv {Ĝ : GHat.{u, v} G} (D : DualData Ĝ) (w : Ĝ.TabIdx → ℂ)
    (hw : Memℓp w 2) :
    Cop μ (fourierInv μ Ĝ w) = fourierInv μ Ĝ (dualMap D (conjTab w)) ∧
      Memℓp (dualMap D (conjTab w)) 2 := by
  set a := dualMap D (conjTab w) with ha
  set B : Ĝ.Charge → Lp ℂ 2 μ := fun l => ∑ X' : Fin (Ĝ.dim (D.dual l)),
    ∑ Y' : Fin (Ĝ.dim (D.dual l)), a ⟨D.dual l, (X', Y')⟩ • coeffFn μ Ĝ ⟨D.dual l, (X', Y')⟩
    with hB
  have h1 : HasSum (fun l => ∑ p : Fin (Ĝ.dim l) × Fin (Ĝ.dim l), w ⟨l, p⟩ • coeffFn μ Ĝ ⟨l, p⟩)
      (fourierInv μ Ĝ w) :=
    (hasSum_fourierInv μ Ĝ w hw).sigma (fun l => hasSum_fintype _)
  have h2 : HasSum B (Cop μ (fourierInv μ Ĝ w)) := by
    have := h1.mapL (Cop μ)
    simp only [Cop_block μ D] at this
    exact this
  have hBn : ∀ l, ∑ p' : Fin (Ĝ.dim (D.dual l)) × Fin (Ĝ.dim (D.dual l)),
      ‖a ⟨D.dual l, p'⟩‖ ^ 2 = ∑ p : Fin (Ĝ.dim l) × Fin (Ĝ.dim l), ‖w ⟨l, p⟩‖ ^ 2 := by
    intro l
    have e1 := parseval μ _ (block_on μ Ĝ (D.dual l)) (fun p' => a ⟨D.dual l, p'⟩)
    have e2 := parseval μ _ (block_on μ Ĝ l) (fun p => w ⟨l, p⟩)
    calc ∑ p' : Fin (Ĝ.dim (D.dual l)) × Fin (Ĝ.dim (D.dual l)), ‖a ⟨D.dual l, p'⟩‖ ^ 2
        = ‖∑ p' : Fin (Ĝ.dim (D.dual l)) × Fin (Ĝ.dim (D.dual l)),
            a ⟨D.dual l, p'⟩ • coeffFn μ Ĝ ⟨D.dual l, p'⟩‖ ^ 2 := e1.symm
      _ = ‖Cop μ (∑ p : Fin (Ĝ.dim l) × Fin (Ĝ.dim l), w ⟨l, p⟩ • coeffFn μ Ĝ ⟨l, p⟩)‖ ^ 2 := by
          rw [Cop_block μ D, Fintype.sum_prod_type]
      _ = ‖∑ p : Fin (Ĝ.dim l) × Fin (Ĝ.dim l), w ⟨l, p⟩ • coeffFn μ Ĝ ⟨l, p⟩‖ ^ 2 := by
          rw [Cop_norm]
      _ = _ := e2
  have hsumw : Summable (fun b => ‖w b‖ ^ 2) := by
    have := hw.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simpa using this
  have hsumw' : Summable (fun l => ∑ p : Fin (Ĝ.dim l) × Fin (Ĝ.dim l), ‖w ⟨l, p⟩‖ ^ 2) := by
    have := (summable_sigma_of_nonneg (fun b => sq_nonneg ‖w b‖)).1 hsumw
    simpa [tsum_fintype] using this.2
  set E : (Σ l : Ĝ.Charge, Fin (Ĝ.dim (D.dual l)) × Fin (Ĝ.dim (D.dual l))) → Ĝ.TabIdx :=
    fun q => ⟨D.dual q.1, q.2⟩ with hEdef
  have hE : Function.Injective E := by
    rintro ⟨l, p⟩ ⟨l', p'⟩ h
    simp only [hEdef, Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hl := dual_inj D h1
    subst hl
    simp only [heq_eq_eq] at h2
    subst h2
    rfl
  have hoff : ∀ b' : Ĝ.TabIdx, b' ∉ Set.range E → ∀ l, D.dual l ≠ b'.1 := by
    intro b' hb' l hl
    apply hb'
    obtain ⟨l', p'⟩ := b'
    simp only at hl
    subst hl
    exact ⟨⟨l, p'⟩, rfl⟩
  have hsuma : Summable (fun b' => ‖a b'‖ ^ 2) := by
    rw [← hE.summable_iff (f := fun b' => ‖a b'‖ ^ 2)]
    · rw [summable_sigma_of_nonneg (f := (fun b' => ‖a b'‖ ^ 2) ∘ E) (fun q => sq_nonneg _)]
      refine ⟨fun l => (hasSum_fintype _).summable, ?_⟩
      simpa [tsum_fintype, hEdef, hBn] using hsumw'
    · intro b' hb'
      simp only [ha]
      rw [dualMap_off D _ b' (hoff b' hb')]
      simp
  have hmem : Memℓp a 2 := by
    apply memℓp_gen
    simpa using hsuma
  refine ⟨?_, hmem⟩
  have hs3 : HasSum (fun b' => a b' • coeffFn μ Ĝ b') (fourierInv μ Ĝ a) := by
    have hs : Summable fun b' => a b' • coeffFn μ Ĝ b' := by
      have := ((coeff_on μ Ĝ).orthogonalFamily).summable_iff_norm_sq_summable a
      simp only [LinearIsometry.toSpanSingleton_apply] at this
      rw [this]
      exact hsuma
    exact hs.hasSum
  have hs4 := hs3.sigma (fun l' => hasSum_fintype (fun p' => a ⟨l', p'⟩ • coeffFn μ Ĝ ⟨l', p'⟩))
  have hs5 : HasSum B (fourierInv μ Ĝ a) := by
    have hzero : ∀ l' ∉ Set.range D.dual,
        (∑ p' : Fin (Ĝ.dim l') × Fin (Ĝ.dim l'), a ⟨l', p'⟩ • coeffFn μ Ĝ ⟨l', p'⟩) = 0 := by
      intro l' hl'
      apply Finset.sum_eq_zero
      intro p' _
      have : ∀ l, D.dual l ≠ (⟨l', p'⟩ : Ĝ.TabIdx).1 := fun l h => hl' ⟨l, h⟩
      simp only [ha]
      rw [dualMap_off D _ _ this, zero_smul]
    have := ((dual_inj_fun D).hasSum_iff hzero).2 hs4
    convert this using 1
    funext l
    simp only [hB, Function.comp, Fintype.sum_prod_type]
  exact h2.unique hs5

end clemma

section partBC

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

private lemma Cop_smul_entry {N : ℕ} (ρ : UnitaryRep G N) (y x : Fin N) (f : Lp ℂ 2 μ) :
    Cop μ (entryLinf μ ρ y x • f : Lp ℂ 2 μ) =
      (entryLinf' μ (conjMap ρ) y x • Cop μ f : Lp ℂ 2 μ) := by
  apply Lp.ext
  filter_upwards [Cop_ae μ (entryLinf μ ρ y x • f : Lp ℂ 2 μ),
    Lp.coeFn_lpSMul (r := 2) (entryLinf μ ρ y x) f, entry_ae μ ρ y x,
    Lp.coeFn_lpSMul (r := 2) (entryLinf' μ (conjMap ρ) y x) (Cop μ f),
    entry'_ae μ (conjMap ρ) y x, Cop_ae μ f] with g h1 h2 h3 h4 h5 h6
  rw [h1, h2, h4]
  simp only [Pi.smul_apply', smul_eq_mul]
  rw [h3, h5, h6]
  simp only [conjMap, ContinuousMap.coe_mk, Matrix.map_apply, star_mul']

private lemma Cop_oracle {N : ℕ} (ρ : UnitaryRep G N) (φ : Fin N → Lp ℂ 2 μ) (y : Fin N) :
    Cop μ (PathRecording.oracle μ ρ φ y) =
      matOracle μ (conjMap ρ) (fun x => Cop μ (φ x)) y := by
  unfold PathRecording.oracle matOracle
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Cop_smul_entry μ ρ y x (φ x)

private lemma Iop_eq (f : Lp ℂ 2 μ) : Iop μ f = Cop μ (Kop μ f) := by
  show Iop μ f = Cop μ (Cop μ (Iop μ f))
  rw [Cop_Cop]

private lemma Iop_Iop (f : Lp ℂ 2 μ) : Iop μ (Iop μ f) = f := by
  apply Lp.ext
  filter_upwards [Iop_ae μ (Iop μ f), ae_comp_inv μ (Iop_ae μ f)] with g h1 h2
  rw [h1, h2]
  simp

private lemma Iop_smul_entry {N : ℕ} (ρ : UnitaryRep G N) (y x : Fin N) (f : Lp ℂ 2 μ) :
    Iop μ (entryLinf μ ρ y x • f : Lp ℂ 2 μ) =
      (entryLinf' μ (adjMap ρ) y x • Iop μ f : Lp ℂ 2 μ) := by
  apply Lp.ext
  filter_upwards [Iop_ae μ (entryLinf μ ρ y x • f : Lp ℂ 2 μ),
    ae_comp_inv μ (Lp.coeFn_lpSMul (r := 2) (entryLinf μ ρ y x) f),
    ae_comp_inv μ (entry_ae μ ρ y x),
    Lp.coeFn_lpSMul (r := 2) (entryLinf' μ (adjMap ρ) y x) (Iop μ f),
    entry'_ae μ (adjMap ρ) y x, Iop_ae μ f] with g h1 h2 h3 h4 h5 h6
  rw [h1, h2, h4]
  simp only [Pi.smul_apply', smul_eq_mul]
  rw [h3, h5, h6]
  simp only [adjMap, ContinuousMap.coe_mk, Matrix.conjTranspose_apply, rep_inv]

private lemma Iop_oracle {N : ℕ} (ρ : UnitaryRep G N) (φ : Fin N → Lp ℂ 2 μ) (y : Fin N) :
    Iop μ (PathRecording.oracle μ ρ φ y) =
      matOracle μ (adjMap ρ) (fun x => Iop μ (φ x)) y := by
  unfold PathRecording.oracle matOracle
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Iop_smul_entry μ ρ y x (φ x)

private lemma memℓp_conj {Ĝ : GHat.{u, v} G} (w : Ĝ.TabIdx → ℂ) (hw : Memℓp w 2) :
    Memℓp (conjTab w) 2 := by
  apply memℓp_gen
  have := hw.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa [conjTab] using this

private lemma memℓp_swap {Ĝ : GHat.{u, v} G} (w : Ĝ.TabIdx → ℂ) (hw : Memℓp w 2) :
    Memℓp (swapTab w) 2 := by
  apply memℓp_gen
  have := hw.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have h2 := (swapE Ĝ).summable_iff.2 this
  exact h2

private lemma conj_conjDualMap {Ĝ : GHat.{u, v} G} (D : DualData Ĝ) (w : Ĝ.TabIdx → ℂ) :
    conjTab (conjDualMap D w) = dualMap D (conjTab w) := by
  funext b'
  simp only [conjTab, conjDualMap, dualMap]
  rw [tsum_star]
  congr 1
  funext b
  rw [star_mul', star_star]

end partBC

/-- Foxman, Lombardi, Ma, Nehoran, Wright, *Quantum Lazy Sampling and Path Recording for Any Group*,
arXiv:2606.30281v2, Theorem 1.3, p.9 (with footnote 9 and its proof in §4.2.2, pp.51–52): given
black-box access to `Q^{Tab}_ρ`, the tableau oracles `Q^{Tab}_{ρ⊤}`, `Q^{Tab}_{ρ*}`, `Q^{Tab}_{ρ†}`
are each implemented by a single application of `Q^{Tab}_ρ` (or of its complex conjugate
`\overline{Q^{Tab}_ρ}`, for conjugate and transpose queries) with simple pre- and post-processing.
Precisely: for every map `T` on `V ⊗ Tab(Ĝ)` with `Q_ρ (I ⊗ F⁻¹) = (I ⊗ F⁻¹) T` on square-summable
inputs (so `T = Q^{Tab}_ρ`), and every square-summable input,
1. `Q_{ρ⊤} (I ⊗ F⁻¹) = (I ⊗ F⁻¹) (I ⊗ Sw) \overline{T} (I ⊗ Sw)`;
2. `Q_{ρ*} (I ⊗ F⁻¹) = (I ⊗ F⁻¹) (I ⊗ D_J) \overline{T} (I ⊗ \overline{D_J})`;
3. `Q_{ρ†} (I ⊗ F⁻¹) = (I ⊗ F⁻¹) (I ⊗ D_J Sw) T (I ⊗ D_J Sw)`,
where `\overline{T} = K T K`, `Sw : |λ,X,Y⟩ ↦ |λ,Y,X⟩`, and `D_J` is the relabelling between an irrep
and its dual. The pre- and post-processing depend only on `Ĝ` and `J`, not on `ρ` or `T`.

**Formalization Note.**
* `V ⊗ Tab(Ĝ)` is `Fin N → (TabIdx Ĝ → ℂ)`; an input is square-summable when every component is
  (`Memℓp · 2`). `I ⊗ F⁻¹` is `fourierInv μ Ĝ` componentwise; `Q_ρ` is the published `oracle`, and
  `Q_{ρ⊤}, Q_{ρ*}, Q_{ρ†}` are `matOracle` of `ρ(g)⊤`, `\overline{ρ(g)}`, `ρ(g)†` in the basis `B(V)`.
* `T` is an arbitrary map, required to preserve square-summability and to satisfy the intertwining
  on square-summable inputs; this determines `T` there, since `F⁻¹` is injective (Lemma 3.8).
* `μ` is a regular left Haar probability measure (Definition 3.1: "regular Borel"), so inversion
  preserves it. -/
theorem solution {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] [μ.Regular] (Ĝ : GHat.{u, v} G) (D : DualData Ĝ) {N : ℕ}
    (ρ : UnitaryRep G N) (T : (Fin N → Ĝ.TabIdx → ℂ) → (Fin N → Ĝ.TabIdx → ℂ))
    (hT : ∀ w : Fin N → Ĝ.TabIdx → ℂ, (∀ x, Memℓp (w x) 2) →
      (∀ x, Memℓp (T w x) 2) ∧
        PathRecording.oracle μ ρ (fun x => fourierInv μ Ĝ (w x)) =
          fun x => fourierInv μ Ĝ (T w x))
    (w : Fin N → Ĝ.TabIdx → ℂ) (hw : ∀ x, Memℓp (w x) 2) :
    matOracle μ (transposeMap ρ) (fun x => fourierInv μ Ĝ (w x)) =
        (fun x => fourierInv μ Ĝ
          (swapTab (conjTab (T (fun x' => conjTab (swapTab (w x'))) x)))) ∧
    matOracle μ (conjMap ρ) (fun x => fourierInv μ Ĝ (w x)) =
        (fun x => fourierInv μ Ĝ
          (dualMap D (conjTab (T (fun x' => conjTab (conjDualMap D (w x'))) x)))) ∧
    matOracle μ (adjMap ρ) (fun x => fourierInv μ Ĝ (w x)) =
        (fun x => fourierInv μ Ĝ
          (dualMap D (swapTab (T (fun x' => dualMap D (swapTab (w x'))) x)))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- transpose
    have hw' : ∀ x, Memℓp (conjTab (swapTab (w x))) 2 :=
      fun x => memℓp_conj _ (memℓp_swap _ (hw x))
    obtain ⟨_, hT2⟩ := hT (fun x' => conjTab (swapTab (w x'))) hw'
    funext y
    calc matOracle μ (transposeMap ρ) (fun x => fourierInv μ Ĝ (w x)) y
        = matOracle μ (transposeMap ρ) (fun x => Kop μ (Kop μ (fourierInv μ Ĝ (w x)))) y := by
          simp only [Kop_Kop]
      _ = Kop μ (PathRecording.oracle μ ρ (fun x => Kop μ (fourierInv μ Ĝ (w x))) y) :=
          (Kop_oracle μ ρ _ y).symm
      _ = Kop μ (PathRecording.oracle μ ρ
            (fun x => fourierInv μ Ĝ (conjTab (swapTab (w x)))) y) := by
          simp only [Kop_fourierInv]
      _ = Kop μ (fourierInv μ Ĝ (T (fun x' => conjTab (swapTab (w x'))) y)) := by
          rw [hT2]
      _ = fourierInv μ Ĝ (swapTab (conjTab (T (fun x' => conjTab (swapTab (w x'))) y))) := by
          rw [Kop_fourierInv]
          rfl
  · -- conjugate
    have hw' : ∀ x, Memℓp (dualMap D (conjTab (w x))) 2 :=
      fun x => (Cop_fourierInv μ D (w x) (hw x)).2
    have harg : (fun x' => conjTab (conjDualMap D (w x'))) = fun x' => dualMap D (conjTab (w x')) := by
      funext x'
      exact conj_conjDualMap D (w x')
    obtain ⟨hT1, hT2⟩ := hT (fun x' => dualMap D (conjTab (w x'))) hw'
    rw [harg]
    funext y
    calc matOracle μ (conjMap ρ) (fun x => fourierInv μ Ĝ (w x)) y
        = matOracle μ (conjMap ρ) (fun x => Cop μ (Cop μ (fourierInv μ Ĝ (w x)))) y := by
          simp only [Cop_Cop]
      _ = Cop μ (PathRecording.oracle μ ρ (fun x => Cop μ (fourierInv μ Ĝ (w x))) y) :=
          (Cop_oracle μ ρ _ y).symm
      _ = Cop μ (PathRecording.oracle μ ρ
            (fun x => fourierInv μ Ĝ (dualMap D (conjTab (w x)))) y) := by
          congr 2
          funext x
          exact (Cop_fourierInv μ D (w x) (hw x)).1
      _ = Cop μ (fourierInv μ Ĝ (T (fun x' => dualMap D (conjTab (w x'))) y)) := by
          rw [hT2]
      _ = fourierInv μ Ĝ (dualMap D (conjTab (T (fun x' => dualMap D (conjTab (w x'))) y))) :=
          (Cop_fourierInv μ D _ (hT1 y)).1
  · -- adjoint
    have hIF : ∀ u : Ĝ.TabIdx → ℂ, Memℓp u 2 →
        Iop μ (fourierInv μ Ĝ u) = fourierInv μ Ĝ (dualMap D (swapTab u)) ∧
          Memℓp (dualMap D (swapTab u)) 2 := by
      intro u hu
      have h1 := Cop_fourierInv μ D (conjTab (swapTab u)) (memℓp_conj _ (memℓp_swap _ hu))
      have hcc : conjTab (conjTab (swapTab u)) = swapTab u := by
        funext b; simp [conjTab]
      rw [hcc] at h1
      refine ⟨?_, h1.2⟩
      rw [Iop_eq, Kop_fourierInv, h1.1]
    have hw' : ∀ x, Memℓp (dualMap D (swapTab (w x))) 2 := fun x => (hIF (w x) (hw x)).2
    obtain ⟨hT1, hT2⟩ := hT (fun x' => dualMap D (swapTab (w x'))) hw'
    funext y
    calc matOracle μ (adjMap ρ) (fun x => fourierInv μ Ĝ (w x)) y
        = matOracle μ (adjMap ρ) (fun x => Iop μ (Iop μ (fourierInv μ Ĝ (w x)))) y := by
          simp only [Iop_Iop]
      _ = Iop μ (PathRecording.oracle μ ρ (fun x => Iop μ (fourierInv μ Ĝ (w x))) y) :=
          (Iop_oracle μ ρ _ y).symm
      _ = Iop μ (PathRecording.oracle μ ρ
            (fun x => fourierInv μ Ĝ (dualMap D (swapTab (w x)))) y) := by
          congr 2
          funext x
          exact (hIF (w x) (hw x)).1
      _ = Iop μ (fourierInv μ Ĝ (T (fun x' => dualMap D (swapTab (w x'))) y)) := by
          rw [hT2]
      _ = fourierInv μ Ĝ (dualMap D (swapTab (T (fun x' => dualMap D (swapTab (w x'))) y))) :=
          (hIF _ (hT1 y)).1
