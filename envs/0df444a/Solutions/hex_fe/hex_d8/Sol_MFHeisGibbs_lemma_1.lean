-- Prove2me | solution 1 for MFHeisGibbs.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T02:37:51.190575+00:00
-- url     : https://prove2.me/submissions/0d682595-f21b-4271-9a6b-02d333ddfbf9

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Mathlib
noncomputable section
set_option maxHeartbeats 2400000
section
open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate
namespace PhaseDiagram
noncomputable def phaseFactor (t w : ℝ) : ℂ := Complex.exp (I * (t : ℂ) * (w : ℂ))
private theorem phaseFactor_pair (t u v : ℝ) :
    conj (phaseFactor t u) * phaseFactor t v = phaseFactor t (v-u) := by
  simp only [phaseFactor, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring
theorem integral_fourier_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (S : Finset ι) (ω : ι → ℝ) (Z : ι → E) (c : ι → ℂ)
    (w : ℝ → ℝ) (F : ℝ → ℂ) (hw : Integrable w)
    (hF : ∀ x : ℝ, ∫ t : ℝ, phaseFactor t x * (w t : ℂ) = F x) :
    (∫ t : ℝ, (inner ℂ (∑ i ∈ S, (c i * phaseFactor t (ω i)) • Z i)
      (∑ i ∈ S, (c i * phaseFactor t (ω i)) • Z i)).re * w t) =
      (∑ i ∈ S, ∑ j ∈ S, (conj (c i) * c j * inner ℂ (Z i) (Z j)) * F (ω j - ω i)).re := by
  let M (i j : ι) := conj (c i) * c j * inner ℂ (Z i) (Z j)
  let T (i j : ι) (t : ℝ) := M i j * (phaseFactor t (ω j - ω i) * (w t : ℂ))
  have hT (i j : ι) : Integrable (T i j) := by
    apply Integrable.const_mul
    apply hw.ofReal.bdd_mul (c := 1)
    · exact (show Continuous (fun t => phaseFactor t (ω j - ω i)) by unfold phaseFactor; fun_prop).aestronglyMeasurable
    · filter_upwards with t
      simp [phaseFactor, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have expand (t : ℝ) :
      inner ℂ (∑ i ∈ S, (c i * phaseFactor t (ω i)) • Z i)
        (∑ i ∈ S, (c i * phaseFactor t (ω i)) • Z i) * (w t : ℂ) =
        ∑ i ∈ S, ∑ j ∈ S, T i j t := by
    rw [sum_inner]
    simp_rw [inner_sum]
    simp only [inner_smul_left, inner_smul_right, map_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp only [M, T]
    rw [← phaseFactor_pair]
    ring
  calc
    _ = ∫ t : ℝ, (∑ i ∈ S, ∑ j ∈ S, T i j t).re := by
      apply integral_congr_ae
      filter_upwards with t
      rw [← expand, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    _ = (∫ t : ℝ, ∑ i ∈ S, ∑ j ∈ S, T i j t).re :=
      integral_re (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hT i j)
    _ = _ := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hT i j]
      simp only [integral_finsetSum _ fun j _ => hT _ j, T, integral_const_mul, hF, M]
end PhaseDiagram
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }
end DaviesMissionPort
end
section
namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl
theorem bohrFrequencies_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    MFHeisGibbs.bohrFreqs hH =
      Finset.univ.image (fun p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH =>
        (p.1 : ℝ) - (p.2 : ℝ)) := by
  classical
  ext w
  simp only [MFHeisGibbs.bohrFreqs, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
theorem bohrComponent_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : Matrix d d ℂ) (w : ℝ) :
    MFHeisGibbs.bohrComp hH A w =
      ∑ p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH,
        if (p.1 : ℝ) - (p.2 : ℝ) = w then
          cfc (Set.indicator {(p.1 : ℝ)} (1 : ℝ → ℝ)) H * A *
            cfc (Set.indicator {(p.2 : ℝ)} (1 : ℝ → ℝ)) H else 0 := by
  classical
  let levels := MFHeisGibbs.specFinset hH
  let f (x y : ℝ) : Matrix d d ℂ :=
    if x - y = w then cfc (Set.indicator {x} (1 : ℝ → ℝ)) H * A *
      cfc (Set.indicator {y} (1 : ℝ → ℝ)) H else 0
  simp only [MFHeisGibbs.bohrComp, specProj_cfc, Fintype.sum_prod_type]
  change (∑ x ∈ levels, ∑ y ∈ levels, f x y) = ∑ x : levels, ∑ y : levels, f x y
  rw [Finset.sum_coe_sort levels (fun x : ℝ => ∑ y : levels, f x y)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort levels (f x)).symm
end HeisenbergPort
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
end Matrix
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.mul_cfc, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem IsHermitian.sum_eigenspaceProj_of_subset_spectrum {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {s : Finset ℝ} (hs : spectrum ℝ A ⊆ ↑s) :
    ∑ μ ∈ s, eigenspaceProj A μ = 1 := by
  simp only [eigenspaceProj_def]
  rw [← cfc_sum (fun μ ↦ Set.indicator {μ} (1 : ℝ → ℝ)) A s
      (fun μ _ ↦ A.finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro μ _ hμx
    exact Set.indicator_of_notMem (by simp [hμx.symm]) 1
  · intro hx'
    exact False.elim (hx' (hs hx))
end PaperLib.Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]
theorem sum_energyLevel_projectors (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    ∑ μ ∈ energyLevels H hH, PaperLib.Matrix.eigenspaceProj H μ = 1 :=
  PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH
    (energyLevels_eq_spectrum H hH).ge
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)
private theorem thermalWeight_mul_projector (H : Matrix d d ℂ) (β μ : ℝ) :
    thermalWeight H β * PaperLib.Matrix.eigenspaceProj H μ =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  rw [thermalWeight, PaperLib.Matrix.eigenspaceProj_def, ← cfc_mul _ _ H
    (H.finite_real_spectrum.continuousOn _) (H.finite_real_spectrum.continuousOn _),
    ← cfc_const_mul _ _ H (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  by_cases hx : x = μ <;> simp [hx]
private theorem projector_mul_thermalWeight (H : Matrix d d ℂ) (β μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj H μ * thermalWeight H β =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  have h := congrArg Matrix.conjTranspose (thermalWeight_mul_projector H β μ)
  simpa only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H β).eq,
    PaperLib.Matrix.eigenspaceProj_conjTranspose, Matrix.conjTranspose_smul,
    star_trivial] using h
theorem thermalWeight_mul_component (H : Matrix d d ℂ) (hH : H.IsHermitian) (β ω : ℝ)
    (J : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    thermalWeight H β * sectorComponent E P J ω =
      Real.exp (-β * ω) • (sectorComponent E P J ω * thermalWeight H β) := by
  intro E P
  unfold sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · change (p.1 : ℝ) - (p.2 : ℝ) = ω at h
    simp only [P, ← mul_assoc, thermalWeight_mul_projector, Matrix.smul_mul]
    rw [mul_assoc _ _ (thermalWeight H β), projector_mul_thermalWeight, Matrix.mul_smul, smul_smul]
    rw [← Real.exp_add, ← h]
    congr 2
    ring
  · simp
theorem neg_mem_sectorFrequencies (E : ι → ℝ) (ω : ℝ) :
    -ω ∈ sectorFrequencies E ↔ ω ∈ sectorFrequencies E := by
  classical
  simp only [sectorFrequencies, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨⟨x, y⟩, h⟩ <;> refine ⟨(y, x), ?_⟩ <;> dsimp at * <;> linarith
omit [DecidableEq d] in
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))
theorem sum_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (X : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, bohrComponent H hH ω X = X := by
  classical
  let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
  let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
  have hmem (p : energyLevels H hH × energyLevels H hH) :
      E p.1 - E p.2 ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have hsum : ∑ μ, P μ = 1 := by
    rw [Finset.sum_coe_sort]
    exact sum_energyLevel_projectors H hH
  change ∑ ω ∈ sectorFrequencies E, ∑ p : energyLevels H hH × energyLevels H hH,
    (if E p.1 - E p.2 = ω then P p.1 * X * P p.2 else 0) = X
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, hmem, ite_true, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]
theorem hamiltonian_commutator_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (ω : ℝ) (X : Matrix d d ℂ) :
    H * bohrComponent H hH ω X - bohrComponent H hH ω X * H = ω • bohrComponent H hH ω X := by
  unfold bohrComponent sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · rw [← mul_assoc, ← mul_assoc, PaperLib.Matrix.IsHermitian.mul_eigenspaceProj hH,
      mul_assoc _ _ H, PaperLib.Matrix.IsHermitian.eigenspaceProj_mul hH]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    exact congrArg (· • _) (by exact_mod_cast h : ((p.1 : ℝ) : ℂ) - ((p.2 : ℝ) : ℂ) = (ω : ℂ))
  · simp
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
variable {ι a : Type*} [Fintype ι] [Fintype a]
variable [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix ComplexConjugate
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
private theorem exp_eq_thermalWeight (n : ℕ) (t : ℝ) :
    NormedSpace.exp ((-(t : ℂ)) • Hn n) = thermalWeight (Hn n) t := by
  unfold thermalWeight
  rw [cfc_comp_const_mul (-t) Real.exp (Hn n) Real.continuous_exp.continuousOn
    (Hn_isHermitian n).isSelfAdjoint]
  rw [CFC.real_exp_eq_normedSpace_exp ((isSelfAdjoint_iff.mpr (star_trivial (-t))).smul
    (Hn_isHermitian n).isSelfAdjoint)]
  congr 1
  rw [← Complex.ofReal_neg, Complex.coe_smul]
theorem kmsInner_eq_gibbsKMS {n : ℕ} (β : ℝ) (X Y : Op n) :
    kmsInner β X Y = gibbsKMS (Hn n) β X Y := by
  have hZ : partition β n = thermalPartition (Hn n) β := by
    rw [partition, exp_eq_thermalWeight, thermalPartition]
  have he : NormedSpace.exp ((-(((1 / 2 : ℝ) * β : ℝ) : ℂ)) • Hn n) =
      thermalWeight (Hn n) (β / 2) := by rw [exp_eq_thermalWeight, one_div_mul_eq_div]
  simp only [kmsInner, rhoPow, he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, ← Complex.ofReal_mul, ← Real.rpow_add (partition_pos n β)]
  rw [show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, hZ, gibbsKMS,
    Complex.ofReal_inv]
  simp only [div_eq_inv_mul]
end DaviesMissionPort
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 DaviesMissionPort
namespace PhaseDiagram
private def AtFrequency {n : ℕ} (w : ℝ) (A : Op n) : Prop :=
  Hn n * A - A * Hn n = w • A
theorem mission_bohr_component {n : ℕ} (w : ℝ) (A : Op n) :
    MFHeisGibbs.bohrComp (Hn_isHermitian n) A w =
      bohrComponent (Hn n) (Hn_isHermitian n) w A := by
  have hH := Hn_isHermitian n
  have levels : energyLevels (Hn n) hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  rw [HeisenbergPort.bohrComponent_subtype, bohrComponent, sectorComponent, levels]
  rfl
theorem pauli_frequency {n : ℕ} (i : Fin n) (a : Fin 3) (w : ℝ) :
    Hn n * sig i a w - sig i a w * Hn n = w • sig i a w := by
  rw [sig, mission_bohr_component]
  exact hamiltonian_commutator_bohrComponent ..
private theorem AtFrequency.mul {n : ℕ} {w v : ℝ} {A B : Op n}
    (ha : AtFrequency w A) (hb : AtFrequency v B) : AtFrequency (w + v) (A * B) := by
  calc
    _ = (Hn n * A - A * Hn n) * B + A * (Hn n * B - B * Hn n) := by noncomm_ring
    _ = _ := by rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, add_smul]
private theorem AtFrequency.adj {n : ℕ} {w : ℝ} {A : Op n} (ha : AtFrequency w A) :
    AtFrequency (-w) Aᴴ := by
  have h := congrArg Matrix.conjTranspose (show Hn n * A - A * Hn n = w • A from ha)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, (Hn_isHermitian n).eq,
    Matrix.conjTranspose_smul, star_trivial] at h
  change _ - _ = (-w) • Aᴴ
  rw [neg_smul, ← h, neg_sub]
theorem pair_rate_frequency {n : ℕ} (i : Fin n) (a : Fin 3) (u v : ℝ) :
    let R := (sig i a u)ᴴ * sig i a v
    Hn n * R - R * Hn n = (-u+v) • R :=
  AtFrequency.mul (AtFrequency.adj (show AtFrequency u (sig i a u) from pauli_frequency i a u))
    (show AtFrequency v (sig i a v) from pauli_frequency i a v)
end PhaseDiagram
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Set Filter Asymptotics Bornology
open scoped Matrix.Norms.L2Operator Topology
variable {d : Type*} [Fintype d] [DecidableEq d]
theorem complexTime_component (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (ω : ℝ) (z : ℂ) (A : Matrix d d ℂ) :
    NormedSpace.exp (z • H) * bohrComponent H hH ω A * NormedSpace.exp (-(z • H)) =
      Complex.exp (z * ω) • bohrComponent H hH ω A := by
  let B := bohrComponent H hH ω A
  let : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : H * B = ω • B + B * H :=
    sub_eq_iff_eq_add.mp (hamiltonian_commutator_bohrComponent H hH ω A)
  have h' : SemiconjBy B (algebraMap ℂ _ (z * ω) + z • H) (z • H) := by
    change B * _ = (z • H) * B
    rw [mul_add, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one, Matrix.mul_smul,
      Matrix.smul_mul, h, smul_add, ← Complex.coe_smul, smul_smul]
  have eh := h'.exp_right.eq.symm
  rw [NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_left ..),
    ← NormedSpace.map_exp (algebraMap ℂ (Matrix d d ℂ)) (continuous_algebraMap ..),
    ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul] at eh
  change NormedSpace.exp (z • H) * B * NormedSpace.exp (-(z • H)) = _
  rw [eh, Matrix.mul_smul, Matrix.smul_mul, mul_assoc,
    ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
    NormedSpace.exp_zero, mul_one]
end Papers.arxiv_2607_21798
end
end
section
namespace PhaseDiagram
open MFHeisGibbs Matrix Papers.arxiv_2607_21798
open scoped Matrix.Norms.L2Operator
theorem heisEvol_sig {n : ℕ} (t w : ℝ) (i : Fin n) (a : Fin 3) :
    heisEvol t (sig i a w) = Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) • sig i a w := by
  unfold heisEvol sig
  rw [mission_bohr_component]
  simpa only [neg_smul] using
    complexTime_component (Hn n) (Hn_isHermitian n) w (Complex.I * (t : ℂ)) (pauliAt i a)
theorem heisEvol_Bjump {n : ℕ} (t β : ℝ) (f : ℝ → ℂ) (i : Fin n) (a : Fin 3) :
    heisEvol t (Bjump β f i a) =
      ∑ w ∈ bohr n, (fTilde f (β*w) * Complex.exp (Complex.I * (t : ℂ) * (w : ℂ))) • sig i a w := by
  unfold Bjump sigFilter
  change _ * (∑ w ∈ bohr n, _ • sig i a w) * _ = _
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro w _
  change _ • heisEvol t (sig i a w) = _
  rw [heisEvol_sig, smul_smul]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMissionPort MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace
namespace PhaseDiagram
theorem local_jump_gram {n : ℕ} (β : ℝ) (f : ℝ → ℂ) (i : Fin n) (a : Fin 3)
    (X : Op n) (w : ℝ → ℝ) (F : ℝ → ℂ) (hw : Integrable w)
    (hF : ∀ x : ℝ, ∫ t : ℝ, phaseFactor t x * (w t : ℂ) = F x) :
    (∫ t : ℝ, kmsNormSq β (MFHeisGibbs.comm (heisEvol t (Bjump β f i a)) X) * w t) =
      (∑ u ∈ bohr n, ∑ v ∈ bohr n,
        (conj (fTilde f (β*u)) * fTilde f (β*v) *
          kmsInner β (MFHeisGibbs.comm (sig i a u) X) (MFHeisGibbs.comm (sig i a v) X)) * F (v-u)).re := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  have expand (t : ℝ) : MFHeisGibbs.comm (heisEvol t (Bjump β f i a)) X =
      ∑ u ∈ bohr n, (fTilde f (β*u) * phaseFactor t u) • MFHeisGibbs.comm (sig i a u) X := by
    rw [heisEvol_Bjump]
    simp only [MFHeisGibbs.comm, phaseFactor, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub, Finset.sum_sub_distrib]
  simp_rw [expand]
  exact integral_fourier_gram (bohr n) id (fun u => MFHeisGibbs.comm (sig i a u) X)
    (fun u => fTilde f (β*u)) w F hw hF
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexConjugate
namespace PhaseDiagram
noncomputable def coherentTest {n : ℕ} (β : ℝ) (X : Op n) : Op n →ₗ[ℂ] ℂ where
  toFun := kmsInner β X
  map_add' A B := by simp [kmsInner, mul_add]
  map_smul' c A := by simp [kmsInner, Matrix.mul_smul]
noncomputable def pairTerm {n : ℕ} (β : ℝ) (X A B : Op n) : ℂ :=
  coherentTest β X (Aᴴ * X * B) - (1/2 : ℂ) * (coherentTest β X (Aᴴ * B * X) + coherentTest β X (X * (Aᴴ * B)))
theorem pairTerm_sum (β : ℝ) {n : ℕ} (X : Op n) (S : Finset ℝ)
    (h : ℝ → ℂ) (F : ℝ → Op n) :
      pairTerm β X (∑ w ∈ S, h w • F w) (∑ w ∈ S, h w • F w) =
      ∑ w ∈ S, ∑ v ∈ S, (conj (h w) * h v) * pairTerm β X (F w) (F v) := by
    simp only [pairTerm, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
      Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, map_sum, map_smul,
      smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro v _
    simp only [← Complex.star_def]
    ring
noncomputable def transitionTest {n : ℕ} (β : ℝ) (X : Op n) :
    Module.End ℂ (Op n) →ₗ[ℂ] ℂ where
  toFun T := coherentTest β X (T X - (1/2 : ℂ) • (T 1 * X + X * T 1))
  map_add' T U := by
    rw [← map_add]
    congr 1
    simp only [LinearMap.add_apply, add_mul, mul_add, smul_add]
    abel
  map_smul' c T := by
    rw [← map_smul]
    congr 1
    simp only [LinearMap.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add,
      RingHom.id_apply, smul_comm c]
theorem transition_single {n : ℕ} (β : ℝ) (X A : Op n) :
    transitionTest β X (sandwich A) = pairTerm β X A A := by
  change coherentTest β X (_ - _ • (_ + _)) = _
  simp [sandwich, conjMap, pairTerm, mul_assoc, mul_add]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis HeisenbergPort
namespace PhaseDiagram
variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J]
noncomputable def pairedGain (A B : J → Matrix d d ℂ) (X : Matrix d d ℂ) := ∑ j, (A j)ᴴ * X * B j
private theorem spectral_pair_gain {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : J → Matrix d d ℂ)
    (ν μ : ℝ) (X : Matrix d d ℂ) :
    let D := fun w => ((specFinset hH).product (specFinset hH)).filter (fun p ↦ p.1 - p.2 = w)
    let P := specProj hH
    pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) X =
      ∑ q ∈ D μ, ∑ p ∈ D ν, (P p.2)ᴴ * jumpTwirl A ((P p.1)ᴴ * X * P q.1) * P q.2 := by
  classical
  intro D P
  have hc (j : J) (w : ℝ) : bohrComp hH (A j) w = ∑ p ∈ D w, P p.1 * A j * P p.2 := by
    simp only [D, P, Finset.sum_filter, bohrComp]
    exact (Finset.sum_product' _ _ _).symm
  simp only [pairedGain, jumpTwirl, hc, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
theorem frequency_pair_covariant (U : Matrix.unitaryGroup d ℂ) {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (A : J → Matrix d d ℂ) (hHU : Commute H U.val)
    (hT : ∀ Y, (Unitary.conjStarAlgAut ℂ _ U) (jumpTwirl A Y) = jumpTwirl A ((Unitary.conjStarAlgAut ℂ _ U) Y))
    (ν μ : ℝ) (X : Matrix d d ℂ) :
    let φ := Unitary.conjStarAlgAut ℂ _ U
    φ (pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) X) =
      pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) (φ X) := by
  intro φ
  change ∀ Y, φ (jumpTwirl A Y) = jumpTwirl A (φ Y) at hT
  have hP (e : ℝ) : φ (specProj hH e) = specProj hH e := by
    change U.val * specProj hH e * U.valᴴ = _
    have h : Commute (specProj hH e) U.val := by rw [specProj_cfc]; exact hHU.cfc_real _
    rw [← h.eq, mul_assoc, (show U.val * U.valᴴ = 1 from U.property.2), mul_one]
  have hpstar (e : ℝ) : φ (specProj hH e)ᴴ = (specProj hH e)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star, hP]
  rw [spectral_pair_gain, spectral_pair_gain, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_mul, hP, hpstar, hT]
end PhaseDiagram
end
section
namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
private def tensor (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)
private theorem tensor_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensor A * tensor B = tensor (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
private theorem tensor_adjoint (A : Fin n → Matrix Bool Bool ℂ) :
    (tensor A)ᴴ = tensor (fun i ↦ (A i)ᴴ) := by
  ext x y
  simp [tensor, Matrix.conjTranspose_apply]
private theorem siteOp_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensor (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensor, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]
private theorem tensor_update_apply (A : Fin n → Matrix Bool Bool ℂ) (i : Fin n)
    (B : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    tensor (Function.update A i B) x y =
      (∏ j ∈ Finset.univ.erase i, A j (x j) (y j)) * B (x i) (y i) := by
  unfold tensor
  rw [Matrix.of_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
private noncomputable def depolarize (B : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (B.trace / 2) • 1 - (1 / 4 : ℂ) • B
private theorem local_conjugations (B : Matrix Bool Bool ℂ) :
    ∑ a : Fin 3, ((1 / 2 : ℂ) • pauli a) * (B * ((1 / 2 : ℂ) • pauli a)) = depolarize B := by
  ext i j
  cases i <;> cases j <;>
    norm_num [Fin.sum_univ_three, depolarize, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fintype.sum_bool, pauli, Matrix.one_apply, Complex.I_mul_I] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring
private theorem twirl_tensor (A : Fin n → Matrix Bool Bool ℂ) :
    pauliTwirl n (tensor A) = ∑ i, tensor (Function.update A i (depolarize (A i))) := by
  simp only [pauliTwirl, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  apply Finset.sum_congr rfl
  intro i _
  have conjugate (a : Fin 3) : spinAt i a * (tensor A * spinAt i a) =
      tensor (Function.update A i (((1/2 : ℂ) • pauli a) * (A i * ((1/2 : ℂ) • pauli a)))) := by
    rw [spinAt, siteOp_tensor, tensor_mul, tensor_mul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  simp_rw [conjugate]
  ext x y
  rw [Matrix.sum_apply]
  simp only [tensor_update_apply, ← Finset.mul_sum]
  congr 1
  simpa only [Matrix.sum_apply] using congrFun (congrFun (local_conjugations (A i)) (x i)) (y i)
private theorem depolarize_covariant (U : Matrix.specialUnitaryGroup Bool ℂ) (B : Matrix Bool Bool ℂ) :
    depolarize ((U : Matrix Bool Bool ℂ) * B * (U : Matrix Bool Bool ℂ)ᴴ) =
      (U : Matrix Bool Bool ℂ) * depolarize B * (U : Matrix Bool Bool ℂ)ᴴ := by
  let g : Matrix Bool Bool ℂ := U
  have h₁ : gᴴ * g = 1 := U.property.1.1
  have h₂ : g * gᴴ = 1 := U.property.1.2
  change depolarize (g * B * gᴴ) = g * depolarize B * gᴴ
  rw [depolarize, Matrix.trace_mul_cycle, h₁, one_mul, depolarize]
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    Matrix.smul_mul, h₂]
private theorem perm_conjugate_apply (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X * (permU π)ᴴ) x y = X (x ∘ π) (y ∘ π) := by
  have mul_left (x z : Fin n → Bool) : (permU π * X) x z = X (x ∘ π) z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
    · simp [permU, Function.comp_def]
    · intro w _ hw
      have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
      simp [permU, h]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π)]
  · rw [mul_left]
    simp [Matrix.conjTranspose_apply, permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, y k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [Matrix.conjTranspose_apply, permU, h]
  · simp
private theorem delta_tensor (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n))
    (A : Fin n → Matrix Bool Bool ℂ) :
    Delta g π (tensor A) = tensor (fun i ↦ g * A (π.symm i) * gᴴ) := by
  have hp : permU π * tensor A * (permU π)ᴴ = tensor (fun i ↦ A (π.symm i)) := by
    ext x y
    rw [perm_conjugate_apply]
    change (∏ i, A i (x (π i)) (y (π i))) = ∏ i, A (π.symm i) (x i) (y i)
    simpa using Equiv.prod_comp π (fun i ↦ A (π.symm i) (x i) (y i))
  change (tensor (fun _ ↦ g) * permU π) * tensor A * (tensor (fun _ ↦ g) * permU π)ᴴ = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = tensor (fun _ : Fin n ↦ g) * (permU π * tensor A * (permU π)ᴴ) *
          (tensor (fun _ : Fin n ↦ g))ᴴ := by simp only [mul_assoc]
    _ = _ := by rw [hp, tensor_adjoint, tensor_mul, tensor_mul]
private theorem commute_tensor (U : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n))
    (A : Fin n → Matrix Bool Bool ℂ) :
    pauliTwirl n (Delta U.val π (tensor A)) = Delta U.val π (pauliTwirl n (tensor A)) := by
  rw [delta_tensor, twirl_tensor, twirl_tensor, map_sum]
  rw [← Equiv.sum_comp π (fun i ↦ tensor (Function.update (fun k ↦ U.val * A (π.symm k) * U.valᴴ)
    i (depolarize (U.val * A (π.symm i) * U.valᴴ))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [delta_tensor, π.symm_apply_apply, depolarize_covariant]
  congr 1
  funext j
  by_cases h : j = π i
  · simp [h]
  · have hj : π.symm j ≠ i := fun he ↦ h (by rw [← he, π.apply_symm_apply])
    simp [h, hj]
private theorem tensor_single (x y : Fin n → Bool) :
    tensor (fun i ↦ Matrix.single (x i) (y i) (1 : ℂ)) = Matrix.single x y 1 := by
  ext a b
  classical
  by_cases h : x = a ∧ y = b
  · rcases h with ⟨rfl,rfl⟩
    simp [tensor, Matrix.single]
  · have hi : ∃ i, x i ≠ a i ∨ y i ≠ b i := by
      by_contra! hg
      exact h ⟨funext fun i ↦ (hg i).1, funext fun i ↦ (hg i).2⟩
    obtain ⟨i,hi⟩ := hi
    rw [Matrix.single_apply_of_ne _ _ _ _ _ h]
    change (∏ j, Matrix.single (x j) (y j) (1 : ℂ) (a j) (b j)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases hi with ha | hb <;> simp_all
theorem lemma_B_4 (n : ℕ) (U : Matrix.specialUnitaryGroup Bool ℂ) (σ : Equiv.Perm (Fin n))
    (X : Op n) :
    pauliTwirl n (Delta U.val σ X) = Delta U.val σ (pauliTwirl n X) := by
  have single (i j : Fin n → Bool) (z : ℂ) : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hentry (i j : Fin n → Bool) (z : ℂ) :
      pauliTwirl n (Delta U.val σ (Matrix.single i j z)) =
        Delta U.val σ (pauliTwirl n (Matrix.single i j z)) := by
    rw [single, ← tensor_single]
    simp only [map_smul, commute_tensor U σ]
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, hentry]
end DaviesPort.TwirlCovariance
namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
end DaviesPort.TwirlCovariance
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
private def tensorMatrix (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)
private theorem tensorMatrix_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
private theorem siteOp_as_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensorMatrix (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensorMatrix, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]
theorem siteOp_mul (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]
end DaviesPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
theorem spinAt_eq_half (i : Fin n) (a : Fin 3) :
    spinAt i a = (1 / 2 : ℂ) • pauliAt i a := by
  ext x y
  simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp
private theorem siteOp_one (i : Fin n) : siteOp i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.one_apply]
  by_cases he : x = y
  · subst y
    simp
  · by_cases hn : ∀ j ≠ i, x j = y j
    · have hi : x i ≠ y i := by
        intro hi
        apply he
        funext j
        by_cases hj : j = i
        · simpa [hj] using hi
        · exact hn j hj
      simp [hi, he]
    · simp [hn, he]
theorem localSpin_sq (i : Fin n) (a : Fin 3) :
    spinAt i a ^ 2 = (1 / 4 : ℂ) • (1 : Op n) := by
  have hpauli : pauli a * pauli a = 1 := by
    fin_cases a <;> ext x y <;> cases x <;> cases y <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, Complex.I_mul_I]
  have hsite : pauliAt i a * pauliAt i a = 1 :=
    (DaviesPort.siteOp_mul i (pauli a) (pauli a)).trans (hpauli ▸ siteOp_one i)
  rw [spinAt_eq_half, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsite]
  norm_num
end DaviesMissionPort
end
section
namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
variable {n : ℕ}
private theorem disjoint_product {i j : Fin n} (hij : i ≠ j) (A B : Matrix Bool Bool ℂ)
    (x y : Fin n → Bool) :
    (siteOp i A * siteOp j B) x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then A (x i) (y i) * B (x j) (y j) else 0 := by
  let z := Function.update x i (y i)
  have hx : ∀ k, k ≠ i → x k = z k := fun k hk ↦ (Function.update_of_ne hk _ _).symm
  have hz : (∀ k, k ≠ j → z k = y k) ↔ ∀ k, k ≠ i → k ≠ j → x k = y k := by
    constructor
    · intro h k hi hj
      rw [hx k hi, h k hj]
    · intro h k hj
      by_cases hi : k = i
      · simp [hi,z]
      · simpa [z,hi] using h k hi hj
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · simp only [siteOp, Matrix.of_apply, if_pos hx, hz]
    by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k <;> simp [h,z,hij.symm]
  · intro w _ hw
    simp only [siteOp, Matrix.of_apply]
    split_ifs with ha hb hb
    · exfalso
      apply hw
      funext k
      by_cases hi : k = i
      · simpa [hi,z] using hb i hij
      · simpa [z,hi] using (ha k hi).symm
    all_goals simp
  · simp
private theorem halfPauli_contraction (a b c d : Bool) :
    ∑ k : Fin 3, (((1 / 2 : ℂ) • pauli k) a b) * (((1 / 2 : ℂ) • pauli k) c d) =
      (if a = d ∧ c = b then 1/2 else 0 : ℂ) - (if a = b ∧ c = d then 1/4 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fin.sum_univ_three, pauli, Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]
theorem pair_spin {i j : Fin n} (hij : i ≠ j) :
    ∑ a, spinAt i a * spinAt j a = (1 / 2 : ℂ) • swapOp i j - (1 / 4 : ℂ) • (1 : Op n) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [spinAt, disjoint_product hij]
  have hs : (∀ k, x k = y ((Equiv.swap i j)⁻¹ k)) ↔
      (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = y j ∧ x j = y i := by
    simp only [Equiv.swap_inv]
    constructor
    · intro h
      exact ⟨fun k hi hj ↦ by simpa [Equiv.swap_apply_of_ne_of_ne hi hj] using h k,
        by simpa using h i, by simpa using h j⟩
    · rintro ⟨h,hi,hj⟩ k
      by_cases h₁ : k = i
      · simpa [h₁] using hi
      by_cases h₂ : k = j
      · simpa [h₂] using hj
      simpa [Equiv.swap_apply_of_ne_of_ne h₁ h₂] using h k h₁ h₂
  have he : x = y ↔ (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = y i ∧ x j = y j := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h,hi,hj⟩
      funext k
      by_cases h₁ : k = i
      · simpa [h₁] using hi
      by_cases h₂ : k = j
      · simpa [h₂] using hj
      exact h k h₁ h₂
  conv_rhs => simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, swapOp, permU,
    Matrix.of_apply, Matrix.one_apply, hs, he]
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · simp only [if_pos h, halfPauli_contraction]
    have ho : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ True := iff_true_intro h
    simp only [ho, true_and]
    split_ifs <;> ring
  · simp [h]
private theorem permU_one : permU (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp [permU, Matrix.one_apply, funext_iff]
theorem permU_mul_left (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X) x y = X (x ∘ π) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [permU, h]
  · simp
theorem permU_mul (π τ : Equiv.Perm (Fin n)) : permU π * permU τ = permU (π * τ) := by
  ext x y
  rw [permU_mul_left]
  simp only [permU, Matrix.of_apply, Function.comp_apply]
  congr 1
  apply propext
  constructor
  · exact fun h k ↦ by simpa using h (π.symm k)
  · exact fun h k ↦ by simpa using h (π k)
theorem permU_adjoint (π : Equiv.Perm (Fin n)) : (permU π)ᴴ = permU π⁻¹ := by
  ext x y
  simp only [permU, Matrix.conjTranspose_apply, Matrix.of_apply, inv_inv]
  have q : (∀ k, y k = x (π⁻¹ k)) ↔ (∀ k, x k = y (π k)) := by
    constructor
    · exact fun h k ↦ by simpa using (h (π k)).symm
    · exact fun h k ↦ by simpa using (h (π⁻¹ k)).symm
  by_cases h : ∀ k, y k = x (π⁻¹ k)
  · rw [if_pos h, if_pos (q.mp h)]
    simp
  · rw [if_neg h, if_neg (mt q.mpr h)]
    simp
theorem permU_unitary (π : Equiv.Perm (Fin n)) :
    permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change permU π * (permU π)ᴴ = 1
  rw [permU_adjoint, permU_mul, mul_inv_cancel, permU_one]
theorem tensorPow_mul (g h : Matrix Bool Bool ℂ) : tensorPow n g * tensorPow n h = tensorPow n (g*h) := by
  ext x y
  simp only [Matrix.mul_apply,tensorPow,Matrix.of_apply,← Finset.prod_mul_distrib,
    Finset.prod_univ_sum,Fintype.piFinset_univ]
theorem tensorPow_adjoint (g : Matrix Bool Bool ℂ) : (tensorPow n g)ᴴ = tensorPow n gᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]
theorem tensorPow_one : tensorPow n (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]
theorem tensorPow_unitary (g : Matrix Bool Bool ℂ) (hg : g ∈ Matrix.unitaryGroup Bool ℂ) :
    tensorPow n g ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change tensorPow n g * (tensorPow n g)ᴴ = 1
  rw [tensorPow_adjoint, tensorPow_mul, (show g * gᴴ = 1 from hg.2), tensorPow_one]
theorem tensorPow_commutes_permU (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n)) :
    Commute (tensorPow n g) (permU π) := by
  change _ * _ = _ * _
  ext x y
  rw [permU_mul_left, Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def, tensorPow]
    simpa using (Equiv.prod_comp π (fun i ↦ g (x i) (y (π.symm i)))).symm
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp
theorem permU_mul_right (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (X * permU π) x y = X x (y ∘ π.symm) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp
theorem permU_local (π : Equiv.Perm (Fin n)) (i : Fin n) (a : Fin 3) :
    permU π * pauliAt i a = pauliAt (π i) a * permU π := by
  ext x y
  rw [permU_mul_left, permU_mul_right]
  simp only [pauliAt, Matrix.of_apply, Function.comp_apply, π.symm_apply_apply]
  have h : (∀ k ≠ i, x (π k) = y k) ↔ ∀ k ≠ π i, x k = y (π.symm k) := by
    constructor
    · intro hx k hk
      have hi : π.symm k ≠ i := fun he ↦ hk (by rw [← he, π.apply_symm_apply])
      simpa using hx (π.symm k) hi
    · intro hx k hk
      simpa using hx (π k) (π.injective.ne hk)
  by_cases hleft : ∀ k ≠ i, x (π k) = y k
  · rw [if_pos hleft, if_pos (h.mp hleft)]
  · rw [if_neg hleft, if_neg (mt h.mpr hleft)]
theorem permU_commutes_Stot (π : Equiv.Perm (Fin n)) (a : Fin 3) :
    Commute (permU π) (Stot n a) := by
  change _ * _ = _ * _
  simp only [Stot, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, permU_local]
  exact congrArg _ (Equiv.sum_comp π (fun i ↦ pauliAt i a * permU π))
private theorem sum_local_spins (a : Fin 3) : (∑ i : Fin n, spinAt i a) = Stot n a := by
  simp only [Stot, spinAt_eq_half, Finset.smul_sum]
private theorem casimir_pairs (n : ℕ) :
    S2tot n = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 3, spinAt i a * spinAt j a := by
  simp only [S2tot, ← sum_local_spins, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
theorem tensorPow_commutes_casimir (n : ℕ) (g : Matrix Bool Bool ℂ) :
    Commute (tensorPow n g) (S2tot n) := by
  rw [casimir_pairs]
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  by_cases h : i = j
  · subst j
    simp only [← sq, localSpin_sq, Finset.sum_const, Finset.card_fin]
    exact ((Commute.one_right _).smul_right _).smul_right _
  · rw [pair_spin h]
    exact ((tensorPow_commutes_permU g (Equiv.swap i j)).smul_right _).sub_right
      ((Commute.one_right _).smul_right _)
theorem permU_commutes_casimir (π : Equiv.Perm (Fin n)) :
    Commute (permU π) (S2tot n) := by
  unfold S2tot
  exact Commute.sum_right _ _ _ fun a _ ↦
    (permU_commutes_Stot π a).mul_right (permU_commutes_Stot π a)
theorem Hn_commutes (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n)) :
    Commute (Hn n) (tensorPow n g * permU π) :=
  ((tensorPow_commutes_casimir n g).symm.mul_right (permU_commutes_casimir π).symm).smul_left _
theorem symmetry_unitary (U : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n)) :
    tensorPow n U.val * permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem (tensorPow_unitary _ U.property.1) (permU_unitary π)
noncomputable def symmetryRep (n : ℕ) :
    Matrix.specialUnitaryGroup Bool ℂ × Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n → Bool) ℂ where
  toFun p := ⟨tensorPow n p.1.val * permU p.2, symmetry_unitary p.1 p.2⟩
  map_one' := by
    apply Subtype.ext
    change tensorPow n 1 * permU 1 = 1
    rw [tensorPow_one, permU_one, one_mul]
  map_mul' p q := by
    apply Subtype.ext
    change tensorPow n (p.1.val * q.1.val) * permU (p.2 * q.2) =
      (tensorPow n p.1.val * permU p.2) * (tensorPow n q.1.val * permU q.2)
    rw [← tensorPow_mul, ← permU_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (tensorPow n q.1.val), (tensorPow_commutes_permU q.1.val p.2).eq,
      mul_assoc]
end DaviesPort.SpinSymmetry
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort.SpinSymmetry DaviesPort.TwirlCovariance
namespace PhaseDiagram
variable {n : ℕ}
private abbrev atom (n : ℕ) (j : Fin n × Fin 3) : Op n := pauliAt j.1 j.2
private theorem raw_gain (X : Op n) : jumpTwirl (atom n) X = (4:ℂ) • pauliTwirl n X := by
  simp only [atom, jumpTwirl, Fintype.sum_prod_type, pauliTwirl, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Finset.smul_sum,
    DaviesMissionPort.spinAt_eq_half, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    (pauliAt_isHermitian _ _).eq, mul_assoc]
  norm_num
theorem pauli_gain_covariant (g : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n)) (X : Op n) :
    jumpTwirl (atom n) (Delta g.val π X) = Delta g.val π (jumpTwirl (atom n) X) := by
  rw [raw_gain, raw_gain, map_smul, lemma_B_4]
theorem fixed_pair_gain_covariant (g : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n))
    (ν μ : ℝ) (X : Op n) :
    pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) (Delta g.val π X) =
      Delta g.val π (pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) X) := by
  let U := symmetryRep n (g,π)
  let φ := Unitary.conjStarAlgAut ℂ _ U
  have base (Y : Op n) : φ (jumpTwirl (atom n) Y) = jumpTwirl (atom n) (φ Y) :=
    (pauli_gain_covariant g π Y).symm
  exact (frequency_pair_covariant U (Hn_isHermitian n) (atom n) (Hn_commutes _ _) base ν μ X).symm
end PhaseDiagram
end
section
namespace MFHeisGibbs
open Matrix DaviesMFHeis DaviesPort DaviesPort.SpinSymmetry DaviesMissionPort
theorem permutation_sector_commutes {n : ℕ} : Pn n ⊆ commH n := by
  intro X hX
  change Commute X ((-(n : ℂ)⁻¹) • S2tot n)
  apply Commute.smul_right
  have spinsum (a : Fin 3) : (∑ i : Fin n, spinAt i a) = Stot n a := by
    simp only [Stot, spinAt_eq_half, Finset.smul_sum]
  have pairs : S2tot n = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 3, spinAt i a * spinAt j a := by
    simp only [S2tot, ← spinsum, Fintype.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [pairs]
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [pair_spin hij.ne]
    exact ((show Commute X (swapOp i j) from hX i j hij).smul_right _).sub_right ((Commute.one_right _).smul_right _)
  · simp only [← sq, localSpin_sq, Finset.sum_const, Finset.card_fin]
    exact ((Commute.one_right _).smul_right _).smul_right _
  · rw [pair_spin hji.ne', show swapOp i j = swapOp j i by rw [swapOp, swapOp, Equiv.swap_comm]]
    exact ((show Commute X (swapOp j i) from hX j i hji).smul_right _).sub_right ((Commute.one_right _).smul_right _)
end MFHeisGibbs
end
section
open Matrix MFHeisGibbs DaviesPort.SpinSymmetry
namespace PhaseDiagram
variable {n : ℕ}
theorem covariant_rate_commutes (T : Op n → Op n)
    (h : ∀ (π : Equiv.Perm (Fin n)) X, T (Delta 1 π X) = Delta 1 π (T X)) : Commute (Hn n) (T 1) := by
  apply Commute.symm
  apply permutation_sector_commutes
  intro i j _
  let P := permU (Equiv.swap i j)
  have hu := permU_unitary (Equiv.swap i j)
  have h1 : P * Pᴴ = 1 := hu.2
  have h2 : Pᴴ * P = 1 := hu.1
  have e := h (Equiv.swap i j) 1
  change T ((tensorPow n 1 * P) * 1 * (tensorPow n 1 * P)ᴴ) = (tensorPow n 1 * P) * T 1 * (tensorPow n 1 * P)ᴴ at e
  rw [tensorPow_one, one_mul, mul_one, h1] at e
  change T 1 * P = P * T 1
  simpa [mul_assoc, h2] using congrArg (· * P) e
theorem fixed_pair_rate_commutes (n : ℕ) (u v : ℝ) :
    Commute (Hn n) (∑ i : Fin n, ∑ a : Fin 3, (sig i a u)ᴴ * sig i a v) := by
  let T := pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 u) (fun j : Fin n × Fin 3 => sig j.1 j.2 v)
  have h := covariant_rate_commutes T fun π X => fixed_pair_gain_covariant (1 : Matrix.specialUnitaryGroup Bool ℂ) π u v X
  simpa [T, pairedGain, Fintype.sum_prod_type] using h
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram
theorem offdiagonal_rate_zero {n : ℕ} {u v : ℝ} (huv : u ≠ v) :
    ∑ i : Fin n, ∑ a : Fin 3, (sig i a u)ᴴ * sig i a v = 0 := by
  let R := ∑ i : Fin n, ∑ a : Fin 3, (sig i a u)ᴴ * sig i a v
  have freq : Hn n * R - R * Hn n = (-u+v) • R := by
    simp only [R, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp_rw [pair_rate_frequency]
  have e := (fixed_pair_rate_commutes n u v).eq
  change Hn n * R = R * Hn n at e
  rw [e, sub_self] at freq
  exact (smul_eq_zero.mp freq.symm).resolve_left (by intro h; apply huv; linarith)
theorem sig_reflect {n : ℕ} (i : Fin n) (a : Fin 3) (u : ℝ) :
    sig i a (-u) = (sig i a u)ᴴ := by
  simp only [sig, mission_bohr_component, bohrComponent]
  have h := sectorComponent_adjoint (fun μ : energyLevels (Hn n) (Hn_isHermitian n) => (μ : ℝ))
    (fun μ => PaperLib.Matrix.eigenspaceProj (Hn n) μ.val)
    (fun μ => PaperLib.Matrix.isHermitian_eigenspaceProj (Hn n) μ.val) (pauliAt i a) u
  rw [(pauliAt_isHermitian i a).eq] at h
  exact h.symm
theorem bohr_closed_neg (n : ℕ) (u : ℝ) : -u ∈ bohr n ↔ u ∈ bohr n := by
  rw [bohr, HeisenbergPort.bohrFrequencies_subtype]
  exact neg_mem_sectorFrequencies _ _
end PhaseDiagram
end
section
section
namespace PhaseDiagram.Weighted
open Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
private abbrev phase_WeightedDivergence_Mat (d : Type*) := Matrix d d ℂ
private def phase_WeightedDivergence_sandwichTrace (R X Y : phase_WeightedDivergence_Mat d) := (R * Xᴴ * R * Y).trace
private theorem phase_WeightedDivergence_sandwichTrace_sub_left (R X Y Z : phase_WeightedDivergence_Mat d) :
    phase_WeightedDivergence_sandwichTrace R (X - Y) Z = phase_WeightedDivergence_sandwichTrace R X Z - phase_WeightedDivergence_sandwichTrace R Y Z := by
  simp only [phase_WeightedDivergence_sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]
private theorem phase_WeightedDivergence_sandwichTrace_left (R B X Y : phase_WeightedDivergence_Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    phase_WeightedDivergence_sandwichTrace R (B * X) Y = (r : ℂ) * phase_WeightedDivergence_sandwichTrace R X (Bᴴ * Y) := by
  unfold phase_WeightedDivergence_sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]
private theorem phase_WeightedDivergence_sandwichTrace_right (R B X Y : phase_WeightedDivergence_Mat d) (t : ℝ)
    (h : R * Bᴴ = t • (Bᴴ * R)) :
    phase_WeightedDivergence_sandwichTrace R (X * B) Y = (t : ℂ) * phase_WeightedDivergence_sandwichTrace R X (Y * Bᴴ) := by
  unfold phase_WeightedDivergence_sandwichTrace
  rw [Matrix.conjTranspose_mul, ← mul_assoc R Bᴴ, h]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ]
  simp only [mul_assoc]
theorem kms_bohr_commutator_left [DecidableEq d] (H : Matrix d d ℂ) (hH : H.IsHermitian) (β u : ℝ)
    (A X Z : Matrix d d ℂ) :
    let B := sectorComponent (fun μ : energyLevels H hH => (μ : ℝ))
      (fun μ => PaperLib.Matrix.eigenspaceProj H μ.val) A u
    gibbsKMS H β (B * X - X * B) Z =
      (Real.exp (-β*u/2) : ℂ) * gibbsKMS H β X (Bᴴ * Z) -
      (Real.exp (β*u/2) : ℂ) * gibbsKMS H β X (Z * Bᴴ) := by
  intro B
  let R := thermalWeight H (β/2)
  have hl : Bᴴ * R = Real.exp (-β*u/2) • (R * Bᴴ) := by
    have e := congrArg Matrix.conjTranspose (thermalWeight_mul_component H hH (β/2) u A)
    rw [show -(β/2)*u = -β*u/2 by ring] at e
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
      (thermalWeight_isHermitian H _).eq] using e
  have hr : R * Bᴴ = Real.exp (β*u/2) • (Bᴴ * R) := by
    rw [hl, smul_smul, ← Real.exp_add, show β*u/2 + -β*u/2 = 0 by ring, Real.exp_zero, one_smul]
  change phase_WeightedDivergence_sandwichTrace R (B*X-X*B) Z / _ = _ * (phase_WeightedDivergence_sandwichTrace R X (Bᴴ*Z) / _) -
    _ * (phase_WeightedDivergence_sandwichTrace R X (Z*Bᴴ) / _)
  rw [phase_WeightedDivergence_sandwichTrace_sub_left, phase_WeightedDivergence_sandwichTrace_left _ _ _ _ _ hl, phase_WeightedDivergence_sandwichTrace_right _ _ _ _ _ hr]
  ring
variable {ι a : Type*} [Fintype ι] [Fintype a]
variable [DecidableEq d]
end PhaseDiagram.Weighted
end
end
section
open Matrix MFHeisGibbs DaviesMissionPort
namespace PhaseDiagram
noncomputable def gainTerm {n : ℕ} (β : ℝ) (X : Op n) (i : Fin n) (a : Fin 3) (u v : ℝ) :=
  coherentTest β X ((sig i a u)ᴴ * X * sig i a v)
noncomputable def leftLoss {n : ℕ} (β : ℝ) (X : Op n) (i : Fin n) (a : Fin 3) (u v : ℝ) :=
  coherentTest β X ((sig i a u)ᴴ * sig i a v * X)
noncomputable def rightLoss {n : ℕ} (β : ℝ) (X : Op n) (i : Fin n) (a : Fin 3) (u v : ℝ) :=
  coherentTest β X (X * ((sig i a u)ᴴ * sig i a v))
theorem summed_losses_vanish {n : ℕ} (β : ℝ) (X : Op n) {u v : ℝ} (h : u ≠ v) :
    (∑ i, ∑ a, leftLoss β X i a u v) = 0 ∧ (∑ i, ∑ a, rightLoss β X i a u v) = 0 := by
  simp only [leftLoss, rightLoss, ← map_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    offdiagonal_rate_zero h, zero_mul, mul_zero, map_zero, and_self]
theorem kms_cross_terms {n : ℕ} (β : ℝ) (X : Op n) (i : Fin n) (a : Fin 3) (u v : ℝ) :
    kmsInner β (MFHeisGibbs.comm (sig i a u) X) (MFHeisGibbs.comm (sig i a v) X) =
      (Real.exp (-β*u/2) : ℂ) * (leftLoss β X i a u v - gainTerm β X i a u v) +
      (Real.exp (β*u/2) : ℂ) * (rightLoss β X i a (-v) (-u) - gainTerm β X i a (-v) (-u)) := by
  have adj (Z : Op n) : kmsInner β (MFHeisGibbs.comm (sig i a u) X) Z =
      (Real.exp (-β*u/2) : ℂ) * coherentTest β X ((sig i a u)ᴴ * Z) -
      (Real.exp (β*u/2) : ℂ) * coherentTest β X (Z * (sig i a u)ᴴ) := by
    simp only [coherentTest, LinearMap.coe_mk, AddHom.coe_mk, kmsInner_eq_gibbsKMS,
      sig, mission_bohr_component, MFHeisGibbs.comm]
    exact Weighted.kms_bohr_commutator_left (Hn n) (Hn_isHermitian n) β u (pauliAt i a) X Z
  rw [adj]
  simp only [MFHeisGibbs.comm, leftLoss, rightLoss, gainTerm, sig_reflect,
    Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul, map_sub, mul_assoc]
  ring
end PhaseDiagram
end
section
open Set
namespace MFHeisGibbs
end MFHeisGibbs
end
section
open MFHeisGibbs Complex
open scoped ComplexConjugate
namespace PhaseDiagram
noncomputable def kernelCoeff (β u v : ℝ) : ℝ := (2 * Real.cosh (β*(v-u)/4))⁻¹
theorem kernelCoeff_pair_neg (β u v : ℝ) : kernelCoeff β (-v) (-u) = kernelCoeff β u v := by
  unfold kernelCoeff
  rw [show -u - -v = v-u by ring]
theorem symmetrized_reflect {f : ℝ → ℂ} (hf : KMSRel f) (x : ℝ) :
    fTilde f (-x) = conj (fTilde f x) := by
  rw [fTilde, fTilde, hf.2 (-x), neg_neg]
  simp only [map_mul, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring
theorem kernel_gain (β u v : ℝ) :
    (Real.exp (β*u/4) * Real.exp (β*v/4) * kernelCoeff β u v) *
       (Real.exp (-β*u/2) + Real.exp (-β*v/2)) = 1 := by
  rw [kernelCoeff, Real.cosh_eq]
  have hpos := Real.exp_pos (β*(v-u)/4)
  have hneg := Real.exp_pos (-(β*(v-u)/4))
  field_simp
  simp only [mul_add, ← Real.exp_add]
  ring_nf
end PhaseDiagram
end
section
open MFHeisGibbs Complex
open scoped ComplexConjugate
namespace PhaseDiagram
noncomputable def gainWeight (f : ℝ → ℂ) (β u v : ℝ) : ℂ :=
  conj (f (β*u)) * f (β*v)
noncomputable def gramWeight (f : ℝ → ℂ) (β u v : ℝ) : ℂ :=
  conj (fTilde f (β*u)) * fTilde f (β*v) * (kernelCoeff β u v : ℂ)
private theorem gramWeight_reverse {f : ℝ → ℂ} (hf : KMSRel f) (β u v : ℝ) :
    gramWeight f β (-v) (-u) = gramWeight f β u v := by
  simp only [gramWeight, mul_neg, symmetrized_reflect hf, Complex.conj_conj, kernelCoeff_pair_neg]
  ring
private theorem gramWeight_gain (f : ℝ → ℂ) (β u v : ℝ) :
    gramWeight f β u v * ((Real.exp (-β*u/2) : ℂ) + (Real.exp (-β*v/2) : ℂ)) = gainWeight f β u v := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (kernel_gain β u v)
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one] at h
  simp only [gramWeight, gainWeight, fTilde, map_mul, Complex.conj_ofReal]
  linear_combination (conj (f (β*u)) * f (β*v)) * h
private theorem sum_flip_frequencies (S : Finset ℝ) (hS : ∀ u : ℝ, -u ∈ S ↔ u ∈ S)
    (g : ℝ → ℝ → ℂ) : ∑ u ∈ S, ∑ v ∈ S, g (-v) (-u) = ∑ u ∈ S, ∑ v ∈ S, g u v := by
  rw [Finset.sum_comm]
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun u => (hS u).symm)
  intro u _
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun v => (hS v).symm)
  intro v _
  rfl
theorem coherent_pair_weights {f : ℝ → ℂ} (hf : KMSRel f) (β : ℝ)
    (S : Finset ℝ) (hS : ∀ u : ℝ, -u ∈ S ↔ u ∈ S)
    (L R G : ℝ → ℝ → ℂ) (hoff : ∀ u v, u ≠ v → L u v = 0 ∧ R u v = 0) :
    (∑ u ∈ S, ∑ v ∈ S, gramWeight f β u v *
      ((Real.exp (-β*u/2) : ℂ) * (L u v - G u v) +
       (Real.exp (β*u/2) : ℂ) * (R (-v) (-u) - G (-v) (-u)))) =
    ∑ u ∈ S, ∑ v ∈ S, gainWeight f β u v * ((L u v + R u v)/2 - G u v) := by
  let Q (u v : ℝ) := gramWeight f β u v * (Real.exp (-β*v/2) : ℂ) * (R u v - G u v)
  have split (u v : ℝ) : gramWeight f β u v *
      ((Real.exp (-β*u/2) : ℂ) * (L u v - G u v) +
       (Real.exp (β*u/2) : ℂ) * (R (-v) (-u) - G (-v) (-u))) =
      gramWeight f β u v * (Real.exp (-β*u/2) : ℂ) * (L u v - G u v) + Q (-v) (-u) := by
    simp only [Q, gramWeight_reverse hf, neg_mul_neg]
    ring
  simp_rw [split]
  simp only [Finset.sum_add_distrib]
  rw [sum_flip_frequencies S hS Q]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  dsimp only [Q]
  rw [← gramWeight_gain]
  by_cases e : u = v
  · subst v; ring
  · obtain ⟨hl,hr⟩ := hoff u v e
    rw [hl,hr]; ring
end PhaseDiagram
end
section
namespace PhaseDiagram
open MFHeisGibbs Papers.arxiv_2607_21798
theorem sum_pauli_components {n : ℕ} (i : Fin n) (a : Fin 3) : ∑ ν ∈ bohr n, sig i a ν = pauliAt i a := by
  have lev : energyLevels (Hn n) (Hn_isHermitian n) = specFinset (Hn_isHermitian n) := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, (Hn_isHermitian n).spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  have freq : bohrFrequencies (Hn n) (Hn_isHermitian n) = bohr n := by
    change Finset.univ.image (fun p : energyLevels (Hn n) (Hn_isHermitian n) × energyLevels (Hn n) (Hn_isHermitian n) => (p.1 : ℝ) - (p.2 : ℝ)) = _
    rw [lev]
    exact (HeisenbergPort.bohrFrequencies_subtype _).symm
  have h := sum_bohrComponent (Hn n) (Hn_isHermitian n) (pauliAt i a)
  rw [freq] at h
  simpa only [sig, mission_bohr_component] using h
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
theorem kms_comm_adjoint {n : ℕ} (β : ℝ) (A X Y : Op n) (hA : Aᴴ = A)
    (h : Commute (rhoPow β (1/2) n) A) :
    kmsInner β (MFHeisGibbs.comm A X) Y = kmsInner β X (MFHeisGibbs.comm A Y) := by
  let R := rhoPow β (1/2) n
  change (R * (A*X-X*A)ᴴ * R * Y).trace = (R * Xᴴ * R * (A*Y-Y*A)).trace
  simp only [conjTranspose_sub, conjTranspose_mul, hA, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
  apply congrArg₂ (· - ·)
  · simp only [mul_assoc]
    rw [h.symm.left_comm]
  · simp only [mul_assoc]
    rw [h.left_comm, Matrix.trace_mul_comm A]
    simp only [R, mul_assoc]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram
noncomputable def lindbladLinear (n : ℕ) :
    Module.End ℂ (Op n) →ₗ[ℂ] Module.End ℂ (Op n) where
  toFun := lindbladOf
  map_add' T U := by
    ext1 X
    simp [lindbladOf, add_mul, mul_add, smul_add]
    abel
  map_smul' c T := by
    ext1 X
    simp [lindbladOf, smul_sub, smul_add, Matrix.smul_mul, Matrix.mul_smul, smul_comm c]
theorem lindbladLinear_sandwich {n : ℕ} (A : Op n) :
    lindbladLinear n (sandwich A) = dissipator A := by
  ext1 X
  simp [lindbladLinear, lindbladOf, sandwich, conjMap, dissipator, mul_assoc]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
open scoped ComplexConjugate InnerProductSpace
namespace PhaseDiagram
private theorem tracial_dissipator {n : ℕ} (A X : Op n) (hA : Aᴴ = A) :
    -(dissipator A X) = (1 / 2 : ℂ) • MFHeisGibbs.comm A (MFHeisGibbs.comm A X) := by
  simp [dissipator, MFHeisGibbs.comm, hA, mul_assoc, sub_mul, mul_sub]
  module
private theorem sandwich_scalar {n : ℕ} (c : ℂ) (A : Op n) :
    sandwich (c • A) = ((‖c‖^2 : ℝ) : ℂ) • sandwich A := by
  ext1 Y
  change (c • A)ᴴ * Y * (c • A) = ((‖c‖^2 : ℝ) : ℂ) • (Aᴴ * Y * A)
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simp only [← Complex.star_def, mul_comm c]
theorem coherent_at_zero (f : ℝ → ℂ) (n : ℕ) :
    LC 0 f n = ((‖f 0‖^2 : ℝ) : ℂ) • ∑ i : Fin n, ∑ a : Fin 3, dissipator (pauliAt i a) := by
  have h (i : Fin n) (a : Fin 3) : sigFilter (fun _ => f 0) i a = f 0 • pauliAt i a := by
    change ∑ w ∈ bohr n, f 0 • sig i a w = _
    rw [← Finset.smul_sum, sum_pauli_components]
  change lindbladLinear n _ = _
  simp only [transC, zero_mul, h, sandwich_scalar, map_sum, map_smul, lindbladLinear_sandwich, Finset.smul_sum]
theorem coherent_tracial_energy {n : ℕ} (f : ℝ → ℂ) (X : Op n) :
    dirichlet 0 (LC 0 f n) X =
      (‖f 0‖^2 / 2) * ∑ i : Fin n, ∑ a : Fin 3, kmsNormSq 0 (MFHeisGibbs.comm (pauliAt i a) X) := by
  have adj (i : Fin n) (a : Fin 3) :
      kmsInner 0 X (MFHeisGibbs.comm (pauliAt i a) (MFHeisGibbs.comm (pauliAt i a) X)) =
      kmsInner 0 (MFHeisGibbs.comm (pauliAt i a) X) (MFHeisGibbs.comm (pauliAt i a) X) := by
    apply (kms_comm_adjoint 0 _ X _ (pauliAt_isHermitian i a).eq _).symm
    simp [rhoPow, Commute, SemiconjBy]
  let C := missionKMSCore n 0
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  have ha (i : Fin n) (a : Fin 3) :
      inner ℂ X (-(dissipator (pauliAt i a) X)) =
      ((1/2 : ℝ) : ℂ) * kmsInner 0 (MFHeisGibbs.comm (pauliAt i a) X) (MFHeisGibbs.comm (pauliAt i a) X) := by
    rw [tracial_dissipator _ X (pauliAt_isHermitian i a).eq, inner_smul_right]
    change (1/2 : ℂ) * kmsInner 0 X _ = _
    rw [adj]
    norm_num
  change (inner ℂ X (-(LC 0 f n X))).re = _
  rw [coherent_at_zero]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, ← smul_neg, ← Finset.sum_neg_distrib,
    inner_smul_right, inner_sum, ha, Complex.re_sum, ← Finset.mul_sum, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, kmsNormSq]
  ring
end PhaseDiagram
end
section
open Matrix MFHeisGibbs MeasureTheory Complex
open scoped ComplexConjugate
namespace PhaseDiagram
private theorem sum_sites_frequencies {M : Type*} [AddCommMonoid M] {n : ℕ}
    (S : Finset ℝ) (g : Fin n → Fin 3 → ℝ → ℝ → M) :
    (∑ i, ∑ a, ∑ u ∈ S, ∑ v ∈ S, g i a u v) =
      ∑ u ∈ S, ∑ v ∈ S, ∑ i, ∑ a, g i a u v := by
  rw [Finset.sum_comm_cycle]
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.sum_comm_cycle
private theorem coherent_energy_expansion {n : ℕ} (β : ℝ) (f : ℝ → ℂ) (X : Op n) :
    dirichlet β (LC β f n) X =
      (∑ u ∈ bohr n, ∑ v ∈ bohr n, gainWeight f β u v *
        (((∑ i, ∑ a, leftLoss β X i a u v) + (∑ i, ∑ a, rightLoss β X i a u v))/2
          - ∑ i, ∑ a, gainTerm β X i a u v)).re := by
  change ((coherentTest β X) (-((LC β f n) X))).re = _
  rw [map_neg]
  change (-(transitionTest β X (transC (fun u => f (β*u)) n))).re = _
  have expand (i : Fin n) (a : Fin 3) :
      pairTerm β X (sigFilter (fun u => f (β*u)) i a) (sigFilter (fun u => f (β*u)) i a) =
        ∑ u ∈ bohr n, ∑ v ∈ bohr n, (conj (f (β*u)) * f (β*v)) *
          pairTerm β X (sig i a u) (sig i a v) :=
    pairTerm_sum β X (bohr n) (fun u => f (β*u)) (sig i a)
  simp only [transC, map_sum, transition_single, expand]
  rw [sum_sites_frequencies]
  apply congrArg Complex.re
  have term (i : Fin n) (a : Fin 3) (u v : ℝ) :
      -(conj (f (β*u)) * f (β*v) * pairTerm β X (sig i a u) (sig i a v)) =
        gainWeight f β u v * ((leftLoss β X i a u v + rightLoss β X i a u v)/2 - gainTerm β X i a u v) := by
    unfold gainWeight pairTerm leftLoss rightLoss gainTerm
    ring
  simp only [← Finset.sum_neg_distrib, term]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
theorem coherent_energy_of_transform {n : ℕ} {β : ℝ} (f : ℝ → ℂ) (hf : KMSRel f)
    (X : Op n)
    (hF : ∀ x : ℝ, ∫ t : ℝ, phaseFactor t x *
      ((β * Real.cosh (2 * Real.pi * t / β))⁻¹ : ℝ) =
      ((2 * Real.cosh (β * x / 4))⁻¹ : ℝ))
    (hm : (∫ t : ℝ, (β * Real.cosh (2 * Real.pi * t / β))⁻¹) = 1/2) :
    dirichlet β (LC β f n) X =
      ∑ i : Fin n, ∑ a : Fin 3, ∫ t : ℝ,
        kmsNormSq β (MFHeisGibbs.comm (heisEvol t (Bjump β f i a)) X) *
        (β * Real.cosh (2 * Real.pi * t / β))⁻¹ := by
  let w (t : ℝ) := (β * Real.cosh (2 * Real.pi * t / β))⁻¹
  let F (x : ℝ) : ℂ := ((2 * Real.cosh (β*x/4))⁻¹ : ℝ)
  have hw : Integrable w := by
    by_contra hn
    have z := integral_undef hn
    change (∫ t, w t) = 1/2 at hm
    rw [z] at hm
    norm_num at hm
  have localEq (i : Fin n) (a : Fin 3) :=
    local_jump_gram β f i a X w F hw hF
  change _ = ∑ i, ∑ a, ∫ t, _ * w t
  simp_rw [localEq]
  simp only [← Complex.re_sum]
  rw [sum_sites_frequencies, coherent_energy_expansion]
  apply congrArg Complex.re
  rw [← coherent_pair_weights hf β (bohr n) (bohr_closed_neg n)
    (fun u v => ∑ i, ∑ a, leftLoss β X i a u v) (fun u v => ∑ i, ∑ a, rightLoss β X i a u v)
    (fun u v => ∑ i, ∑ a, gainTerm β X i a u v) (fun _ _ h => summed_losses_vanish β X h)]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  have term (i : Fin n) (a : Fin 3) :
      (conj (fTilde f (β*u)) * fTilde f (β*v) *
        kmsInner β (MFHeisGibbs.comm (sig i a u) X) (MFHeisGibbs.comm (sig i a v) X)) * F (v-u) =
      gramWeight f β u v * ((Real.exp (-β*u/2) : ℂ) * (leftLoss β X i a u v - gainTerm β X i a u v)
        + (Real.exp (β*u/2) : ℂ) * (rightLoss β X i a (-v) (-u) - gainTerm β X i a (-v) (-u))) := by
    rw [kms_cross_terms]
    unfold gramWeight kernelCoeff F
    ring
  simp only [term, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
end PhaseDiagram
end
section
open Complex MeasureTheory Set
namespace PhaseDiagram
private noncomputable def halfParameter (q : ℝ) : ℂ := 1 / 2 + (q : ℂ) * I
private theorem beta_half (q : ℝ) :
    betaIntegral (halfParameter q) (1 - halfParameter q) =
      ((Real.pi / Real.cosh (Real.pi * q) : ℝ) : ℂ) := by
  rw [betaIntegral_eq_Gamma_mul_div]
  · rw [show halfParameter q + (1 - halfParameter q) = 1 by ring,
      Gamma_one, div_one, Gamma_mul_Gamma_one_sub]
    have phase : (Real.pi : ℂ) * halfParameter q =
        ((Real.pi * q : ℝ) : ℂ) * I + Real.pi / 2 := by
      simp only [halfParameter, ofReal_mul]
      ring
    rw [phase, Complex.sin_add_pi_div_two, Complex.cos_mul_I, ← Complex.ofReal_cosh,
      Complex.ofReal_div]
  · norm_num [halfParameter, Complex.mul_re]
  · norm_num [halfParameter, Complex.mul_re]
private theorem sigmoid_weight (x : ℝ) :
    Real.sigmoid x * Real.exp (-x / 2) = (2 * Real.cosh (x / 2))⁻¹ := by
  let y := Real.exp (x/2)
  have hy : y ≠ 0 := (Real.exp_pos _).ne'
  have h : Real.exp (-x) = y⁻¹ * y⁻¹ := by
    calc
      _ = Real.exp (-(x/2) + -(x/2)) := by congr 1; ring
      _ = _ := by rw [Real.exp_add, Real.exp_neg]
  rw [Real.sigmoid_def, h, Real.cosh_eq, show -x / 2 = -(x/2) by ring, Real.exp_neg]
  change (1 + y⁻¹ * y⁻¹)⁻¹ * y⁻¹ = (2 * ((y + y⁻¹) / 2))⁻¹
  have hpos : 0 < y := Real.exp_pos _
  field_simp
private theorem sigmoid_beta_density (q x : ℝ) :
    let u := Real.sigmoid x
    ((u * (1-u) : ℝ) : ℂ) * ((u : ℂ) ^ (halfParameter q - 1) *
      ((1-u : ℝ) : ℂ) ^ ((1-halfParameter q) - 1)) =
      Complex.exp (I * (q : ℂ) * (x : ℂ)) * ((2 * Real.cosh (x/2))⁻¹ : ℝ) := by
  intro u
  let v := 1-u
  have hu : 0 < u := Real.sigmoid_pos _
  have hv : 0 < v := sub_pos.mpr (Real.sigmoid_lt_one _)
  have hvexp : v = u * Real.exp (-x) := by
    change 1 - Real.sigmoid x = Real.sigmoid x * Real.exp (-x)
    rw [Real.sigmoid_mul_rexp_neg, Real.sigmoid_neg]
  have logv : Real.log v = Real.log u - x := by rw [hvexp, Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  change ((u*v : ℝ) : ℂ) * ((u : ℂ) ^ _ * (v : ℂ) ^ _) = _
  rw [Complex.ofReal_mul]
  have shift (t : ℝ) (ht : 0 < t) (z : ℂ) :
      (t : ℂ) * (t : ℂ) ^ (z-1) = (t : ℂ) ^ z := by
    have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    conv_lhs => lhs; rw [← Complex.cpow_one (t : ℂ)]
    rw [← Complex.cpow_add _ _ hn, show 1+(z-1) = z by ring]
  rw [show (u : ℂ) * v * (_ * _) =
      ((u : ℂ) * (u : ℂ) ^ (halfParameter q - 1)) *
      ((v : ℂ) * (v : ℂ) ^ ((1 - halfParameter q) - 1)) by ring,
    shift u hu, shift v hv,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne'),
    ← Complex.ofReal_log hu.le, ← Complex.ofReal_log hv.le, logv, Complex.ofReal_sub,
    ← Complex.exp_add]
  rw [show (Real.log u : ℂ) * halfParameter q +
      ((Real.log u : ℂ) - (x : ℂ)) * (1-halfParameter q) =
      I*(q : ℂ)*(x : ℂ) + ((Real.log u : ℂ) + ((-x/2 : ℝ) : ℂ)) by
      dsimp [halfParameter]; push_cast; ring, Complex.exp_add, ← Complex.ofReal_add,
    ← Complex.ofReal_exp, Real.exp_add, Real.exp_log hu, sigmoid_weight]
theorem modular_kernel_transform (q : ℝ) :
    ∫ x : ℝ, Complex.exp (I * (q : ℂ) * (x : ℂ)) * ((2 * Real.cosh (x / 2))⁻¹ : ℝ) =
      ((Real.pi / Real.cosh (Real.pi*q) : ℝ) : ℂ) := by
  let G (u : ℝ) : ℂ := (u : ℂ) ^ (halfParameter q - 1) *
    ((1-u : ℝ) : ℂ) ^ ((1 - halfParameter q) - 1)
  let D x := Real.sigmoid x * (1 - Real.sigmoid x)
  have jac := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x (_ : x ∈ (univ : Set ℝ)) => (Real.hasDerivAt_sigmoid x).hasFDerivAt.hasFDerivWithinAt)
    Real.sigmoid_injective.injOn G
  rw [Set.image_univ, Real.range_sigmoid, Measure.restrict_univ] at jac
  have det (x : ℝ) :
      (ContinuousLinearMap.toSpanSingleton ℝ (D x) : ℝ →ₗ[ℝ] ℝ).det = D x := by
    simp
  have applyJac (x : ℝ) :
      |(ContinuousLinearMap.toSpanSingleton ℝ (D x) : ℝ →ₗ[ℝ] ℝ).det| • G (Real.sigmoid x) =
      Complex.exp (I * (q : ℂ) * (x : ℂ)) * ((2 * Real.cosh (x / 2))⁻¹ : ℝ) := by
    rw [det, abs_of_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _)))]
    exact sigmoid_beta_density q x
  rw [← beta_half, betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  simp_rw [show ∀ t : ℝ, (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by intro t; push_cast; rfl]
  change _ = ∫ u in Ioo (0:ℝ) 1, G u
  rw [jac]
  exact integral_congr_ae (.of_forall fun x => (applyJac x).symm)
end PhaseDiagram
end
section
open MeasureTheory
namespace PhaseDiagram
theorem kernel_measure_of_sech_transform
    (transform : ∀ {a : ℝ}, 0 < a → ∀ ω : ℝ,
      ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) /
          Complex.cosh ((a : ℂ) * (t : ℂ)) =
        ((Real.pi / (a * Real.cosh (Real.pi * ω / (2 * a))) : ℝ) : ℂ))
    {β : ℝ} (hβ : 0 < β) :
    (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
        ((β * Real.cosh (2 * Real.pi * t / β))⁻¹ : ℝ) =
      ((2 * Real.cosh (β * ω / 4))⁻¹ : ℝ)) ∧
    (∫ t : ℝ, (β * Real.cosh (2 * Real.pi * t / β))⁻¹) = 1 / 2 := by
  let a := 2 * Real.pi / β
  have ha : 0 < a := div_pos (mul_pos (by norm_num) Real.pi_pos) hβ
  have phase (ω : ℝ) : Real.pi * -ω / (2 * a) = -(β * ω / 4) := by
    dsimp [a]
    field_simp [hβ.ne', Real.pi_ne_zero]
    ring
  have fourier (ω : ℝ) :
      ∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
          ((β * Real.cosh (2 * Real.pi * t / β))⁻¹ : ℝ) =
        ((2 * Real.cosh (β * ω / 4))⁻¹ : ℝ) := by
    calc
      _ = ∫ t : ℝ, (β⁻¹ : ℝ) *
          (Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * (t : ℂ)) /
            Complex.cosh ((a : ℂ) * (t : ℂ))) := by
        apply integral_congr_ae
        filter_upwards with t
        rw [show 2 * Real.pi * t / β = a * t by dsimp [a]; ring]
        rw [Complex.ofReal_neg, show -Complex.I * -(ω : ℂ) * (t : ℂ) =
            Complex.I * (t : ℂ) * (ω : ℂ) by ring,
          ← Complex.ofReal_mul, ← Complex.ofReal_cosh]
        push_cast
        simp only [mul_inv_rev, div_eq_mul_inv]
        ring
      _ = _ := by
        rw [integral_const_mul, transform ha, phase, Real.cosh_neg, ← Complex.ofReal_mul]
        congr 1
        dsimp [a]
        field_simp [hβ.ne', Real.pi_ne_zero, (Real.cosh_pos _).ne']
  refine ⟨fourier, ?_⟩
  have h := fourier 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_div,
    Real.cosh_zero, mul_one, integral_complex_ofReal] at h
  rw [one_div]
  exact_mod_cast h
end PhaseDiagram
end
section
open MeasureTheory Complex
namespace PhaseDiagram
theorem sech_transform_pinned {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) /
        Complex.cosh ((a : ℂ) * (t : ℂ)) =
      ((Real.pi / (a * Real.cosh (Real.pi * ω / (2 * a))) : ℝ) : ℂ) := by
  let q := -ω / (2*a)
  let G (x : ℝ) := Complex.exp (I * (q : ℂ) * (x : ℂ)) * ((2 * Real.cosh (x/2))⁻¹ : ℝ)
  have hg : ∫ x, G x = ((Real.pi / Real.cosh (Real.pi*q) : ℝ) : ℂ) :=
    modular_kernel_transform q
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have eqG (x : ℝ) : Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) /
      Complex.cosh ((a : ℂ) * (x : ℂ)) = (2 : ℂ) * G ((2*a)*x) := by
    dsimp [G]
    rw [show (2*a)*x/2 = a*x by ring, ← Complex.ofReal_mul, ← Complex.ofReal_cosh]
    have hp : I * (q : ℂ) * (((2*a)*x : ℝ) : ℂ) = -I*(ω : ℂ)*(x : ℂ) := by
      dsimp [q]
      push_cast
      field_simp
      <;> ring
    rw [hp]
    push_cast
    simp only [mul_inv_rev, div_eq_mul_inv]
    ring
  simp_rw [eqG]
  rw [integral_const_mul, Measure.integral_comp_mul_left, hg,
    abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) ha)), Complex.real_smul]
  have hq : Real.pi * q = -(Real.pi * ω / (2*a)) := by dsimp [q]; ring
  rw [hq, Real.cosh_neg]
  push_cast
  field_simp
theorem kernel_measure_pinned {β : ℝ} (hβ : 0 < β) :
    (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
        ((β * Real.cosh (2 * Real.pi * t / β))⁻¹ : ℝ) =
      ((2 * Real.cosh (β * ω / 4))⁻¹ : ℝ)) ∧
    (∫ t : ℝ, (β * Real.cosh (2 * Real.pi * t / β))⁻¹) = 1 / 2 :=
  kernel_measure_of_sech_transform sech_transform_pinned hβ
end PhaseDiagram
end
section
open MFHeisGibbs MeasureTheory
namespace PhaseDiagram
theorem coherent_integral (f : ℝ → ℂ) (hf : KMSRel f) (n : ℕ) (hn : 2 ≤ n) :
    (∀ β : ℝ, 0 < β → ∀ X : Op n,
      dirichlet β (LC β f n) X =
        ∑ i : Fin n, ∑ α : Fin 3, ∫ t : ℝ,
          kmsNormSq β (comm (heisEvol t (Bjump β f i α)) X) *
            (β * Real.cosh (2 * Real.pi * t / β))⁻¹) ∧
    (∀ β : ℝ, 0 < β → ∀ ω : ℝ,
      ∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
          ((β * Real.cosh (2 * Real.pi * t / β))⁻¹ : ℝ) =
        ((2 * Real.cosh (β * ω / 4))⁻¹ : ℝ)) ∧
    (∀ β : ℝ, 0 < β → ∫ t : ℝ, (β * Real.cosh (2 * Real.pi * t / β))⁻¹ = 1 / 2) ∧
    (∀ X : Op n, dirichlet 0 (LC 0 f n) X =
        (‖f 0‖ ^ 2 / 2) * ∑ i : Fin n, ∑ α : Fin 3, kmsNormSq 0 (comm (pauliAt i α) X)) := by
  exact ⟨fun β hβ X => coherent_energy_of_transform f hf X (kernel_measure_pinned hβ).1
    (kernel_measure_pinned hβ).2, fun β hβ => (kernel_measure_pinned hβ).1,
    fun β hβ => (kernel_measure_pinned hβ).2, coherent_tracial_energy f⟩
end PhaseDiagram
end
open MFHeisGibbs MeasureTheory
theorem solution (f : ℝ → ℂ) (hf : KMSRel f) (n : ℕ) (hn : 2 ≤ n) :
    (∀ β : ℝ, 0 < β → ∀ X : Op n,
      dirichlet β (LC β f n) X =
        ∑ i : Fin n, ∑ α : Fin 3, ∫ t : ℝ,
          kmsNormSq β (comm (heisEvol t (Bjump β f i α)) X) *
            (β * Real.cosh (2 * Real.pi * t / β))⁻¹) ∧
    (∀ β : ℝ, 0 < β → ∀ ω : ℝ,
      ∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
          ((β * Real.cosh (2 * Real.pi * t / β))⁻¹ : ℝ) =
        ((2 * Real.cosh (β * ω / 4))⁻¹ : ℝ)) ∧
    (∀ β : ℝ, 0 < β → ∫ t : ℝ, (β * Real.cosh (2 * Real.pi * t / β))⁻¹ = 1 / 2) ∧
    (∀ X : Op n, dirichlet 0 (LC 0 f n) X =
        (‖f 0‖ ^ 2 / 2) * ∑ i : Fin n, ∑ α : Fin 3, kmsNormSq 0 (comm (pauliAt i α) X)) := PhaseDiagram.coherent_integral f hf n hn
