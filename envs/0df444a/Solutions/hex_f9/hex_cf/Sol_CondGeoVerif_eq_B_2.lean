-- Prove2me | solution 1 for CondGeoVerif.eq_B_2
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T07:18:25.155465+00:00
-- url     : https://prove2.me/submissions/e3f33a94-9155-49e2-8d73-edc7b7f62995

import Definitions.hex_e6.hex_c0.Def_CondGeoVerif_projClass
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Definitions.hex_b5.hex_74.Def_CondGeoVerif_Jprog
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Definitions.hex_1c.hex_a2.Def_CondGeoVerif_hiddenErr
import Definitions.hex_63.hex_95.Def_CondGeoVerif_risk
section A3Source0

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_matVec_continuous {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (matVec W) := by
  have h : matVec W = (fun x => W.toEuclideanLin x) := by
    funext x
    exact (Matrix.toEuclideanLin_apply W x).symm
  rw [h]
  exact W.toEuclideanLin.continuous_of_finiteDimensional

private theorem cg_transpose_adjoint {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Wᵀ.toEuclideanLin = W.toEuclideanLin.adjoint := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1

theorem cg_matVec_mul {m n p : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin p) ℝ) (x : Vec p) :
    matVec W (matVec V x) = matVec (W * V) x := by
  unfold matVec
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

theorem cg_norm_frame {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) (t : Vec k) :
    ‖matVec W t‖ = ‖t‖ := by
  have hWt : Wᵀ * W = 1 := hW
  have hh : ⟪matVec W t, matVec W t⟫ = ⟪t, matVec Wᵀ (matVec W t)⟫ := by
    simpa only [Matrix.toEuclideanLin_apply, matVec] using
      (show ⟪W.toEuclideanLin t, W.toEuclideanLin t⟫ =
          ⟪t, Wᵀ.toEuclideanLin (W.toEuclideanLin t)⟫ by
        rw [cg_transpose_adjoint, LinearMap.adjoint_inner_right])
  rw [cg_matVec_mul, hWt] at hh
  have h1 : matVec (1 : Matrix (Fin k) (Fin k) ℝ) t = t := by simp [matVec]
  rw [h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (matVec W t), norm_nonneg t]

theorem cg_gauss_frame_map {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) : (gauss d).map (matVec Wᵀ) = gauss k := by
  have hmeas : Measurable (matVec Wᵀ) := (cg_matVec_continuous Wᵀ).measurable
  letI : IsProbabilityMeasure ((gauss d).map (matVec Wᵀ)) := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  calc
    charFun ((gauss d).map (matVec Wᵀ)) t = charFun (gauss d) (matVec W t) := by
      rw [charFun_apply, charFun_apply,
        integral_map hmeas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
      congr 1
      funext x
      have hh : ⟪matVec Wᵀ x, t⟫ = ⟪x, matVec W t⟫ := by
        simpa only [Matrix.toEuclideanLin_apply, matVec] using
          (show ⟪Wᵀ.toEuclideanLin x, t⟫ = ⟪x, W.toEuclideanLin t⟫ by
            rw [← LinearMap.adjoint_inner_right, ← cg_transpose_adjoint, Matrix.transpose_transpose])
      rw [hh]
    _ = charFun (gauss k) t := by rw [charFun_stdGaussian, charFun_stdGaussian, cg_norm_frame hW]

end CondGeoVerif

end A3Source0

section A3Source1

set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory

namespace CondGeoVerif
open scoped Matrix MatrixOrder

theorem cg_ind_bounds (v : Bool) : 0 ≤ ind v ∧ ind v ≤ 1 := by cases v <;> simp [ind]
theorem cg_ind_measurable : Measurable ind := Measurable.of_discrete

theorem cg_coordinate_mean (r : ℕ) (i : Fin r) :
    ∫ z : Vec r, z i ∂(gauss r) = 0 := by
  let L : Vec r →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin r => ℝ) i
  exact integral_strongDual_stdGaussian L

theorem cg_const_alloc {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (fun _ => η) ∈ errorAllocs j η r := by
  refine ⟨measurable_const,fun _ => ⟨hη0,hη1⟩,by simp,?_⟩
  intro _ i
  rw [integral_mul_const,cg_coordinate_mean,zero_mul]

theorem cg_alloc_subset {r : ℕ} {η : ℝ} : errorAllocs 1 η r ⊆ errorAllocs 0 η r := by
  intro e he
  exact ⟨he.1,he.2.1,he.2.2.1,fun h => False.elim ((by decide : (0 : Fin 2) ≠ 1) h)⟩

theorem cg_bounded_alloc_integrable {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) : Integrable e (gauss r) := by
  apply Integrable.of_bound he.aestronglyMeasurable 1
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (hb z).1]
  exact (hb z).2

theorem cg_bounded_obj_integrable {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) {D : Vec r → Bool} (hD : Measurable D) :
    Integrable (fun z => e z * ind (D z)) (gauss r) := by
  apply cg_bounded_alloc_integrable (he.mul (cg_ind_measurable.comp hD))
  intro z
  have H := cg_ind_bounds (D z)
  exact ⟨mul_nonneg (hb z).1 H.1, (mul_le_of_le_one_right (hb z).1 H.2).trans (hb z).2⟩

noncomputable def cgObj {r : ℕ} (D : Vec r → Bool) (e : Vec r → ℝ) : ℝ :=
  ∫ z, e z * ind (D z) ∂(gauss r)

theorem cg_obj_range {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) {D : Vec r → Bool} (hD : Measurable D) :
    0 ≤ cgObj D e ∧ cgObj D e ≤ 1 := by
  constructor
  · exact integral_nonneg (fun z => mul_nonneg (hb z).1 (cg_ind_bounds _).1)
  · have H := integral_mono (cg_bounded_obj_integrable he hb hD)
      (integrable_const (1 : ℝ) (μ:=gauss r)) (fun z =>
        (mul_le_of_le_one_right (hb z).1 (cg_ind_bounds _).2).trans (hb z).2)
    simpa [cgObj] using H

theorem cg_Mprog_bdd {r : ℕ} (j : Fin 2) (η : ℝ) {D : Vec r → Bool} (hD : Measurable D) :
    BddAbove (cgObj D '' errorAllocs j η r) := by
  refine ⟨1,?_⟩
  rintro _ ⟨e,he,rfl⟩
  exact (cg_obj_range he.1 he.2.1 hD).2

theorem cg_Mprog_bounds {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {D : Vec r → Bool} (hD : Measurable D) : 0 ≤ Mprog j η D ∧ Mprog j η D ≤ 1 := by
  let e : Vec r → ℝ := fun _ => η
  have he : e ∈ errorAllocs j η r := cg_const_alloc j hη0 hη1
  change 0 ≤ sSup (cgObj D '' errorAllocs j η r) ∧ _
  refine ⟨(cg_obj_range he.1 he.2.1 hD).1.trans
    (le_csSup (cg_Mprog_bdd j η hD) ⟨e,he,rfl⟩),?_⟩
  exact csSup_le ⟨_,⟨e,he,rfl⟩⟩ (fun _ ⟨a,ha,hr⟩ => hr ▸ (cg_obj_range ha.1 ha.2.1 hD).2)

theorem cg_Mprog_order {r : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {D : Vec r → Bool}
    (hD : Measurable D) : Mprog 1 η D ≤ Mprog 0 η D := by
  change sSup (cgObj D '' errorAllocs 1 η r) ≤ sSup (cgObj D '' errorAllocs 0 η r)
  apply csSup_le (Set.Nonempty.image _ ⟨fun _ => η,cg_const_alloc 1 hη0 hη1⟩)
  rintro _ ⟨e,he,rfl⟩
  exact le_csSup (cg_Mprog_bdd 0 η hD) ⟨e,cg_alloc_subset he,rfl⟩

theorem cg_Mprog_false {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Mprog j η (fun _ : Vec r => false) = 0 := by
  have he : errorAllocs j η r |>.Nonempty := ⟨fun _ => η,cg_const_alloc j hη0 hη1⟩
  have h : (cgObj (fun _ : Vec r => false) '' errorAllocs j η r) = {0} := by
    ext x
    constructor
    · rintro ⟨e,_,rfl⟩
      simp [cgObj,ind]
    · intro H
      obtain ⟨e,he⟩ := he
      exact ⟨e,he,by simpa [cgObj,ind] using H.symm⟩
  change sSup (cgObj (fun _ : Vec r => false) '' errorAllocs j η r)=0
  rw [h,csSup_singleton]

theorem cg_matVec_measurable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (matVec A) := by
  unfold matVec
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun x : Vec n => ∑ j : Fin n, A i j * x j)
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable

theorem cg_Dfga_joint {k : ℕ} (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    Measurable (fun p : Vec k × Vec k => Dfga f g A p.1 p.2) := by
  have h := hg.comp (((cg_matVec_measurable Aᵀ).comp measurable_fst).add
    ((cg_matVec_measurable (sqrtGram A)).comp measurable_snd))
  have hh : (fun p : Vec k × Vec k => Dfga f g A p.1 p.2) =
      fun p => if g (matVec Aᵀ p.1 + matVec (sqrtGram A) p.2) ≠ f p.1 then true else false := by
    funext p
    by_cases h : g (matVec Aᵀ p.1 + matVec (sqrtGram A) p.2) ≠ f p.1 <;> simp [Dfga,h]
  rw [hh]
  exact measurable_const.ite ((measurableSet_eq_fun h (hf.comp measurable_fst)).compl) measurable_const

theorem cg_Dfga_diagonal {k : ℕ} (f : Vec k → Bool) (u z : Vec k) :
    Dfga f f (1 : Matrix (Fin k) (Fin k) ℝ) u z = false := by
  have h₀ : sqrtGram (1 : Matrix (Fin k) (Fin k) ℝ) = 0 := by simp [sqrtGram,CFC.sqrt_zero]
  have h₁ : matVec (1 : Matrix (Fin k) (Fin k) ℝ) u = u := by simp [matVec]
  have h₂ : matVec (0 : Matrix (Fin k) (Fin k) ℝ) z = 0 := by simp [matVec]
  simp [Dfga, h₀,h₁,h₂]

theorem cg_Jprog_diagonal {k : ℕ} (f : Vec k → Bool) (j : Fin 2) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Jprog j f f 1 η=0 := by
  have h (u : Vec k) : Dfga f f (1 : Matrix (Fin k) (Fin k) ℝ) u = fun _ => false :=
    funext (cg_Dfga_diagonal f u)
  simp [Jprog,h,cg_Mprog_false j hη0 hη1]

end CondGeoVerif
end A3Source1

section A3Source2

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix MatrixOrder

namespace CondGeoVerif

theorem cg_splitU_coord {k D : ℕ} (x : Vec (k+D)) (i : Fin k) :
    splitU x i = x (Fin.castAdd D i) := by
  classical
  have H (a : Fin (k+D)) : a.val = i.val ↔ a = Fin.castAdd D i :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  change (∑ a : Fin (k+D), (if a.val = i.val then (1:ℝ) else 0)*x a) = _
  simp [H, ite_mul]

theorem cg_splitU_continuous {k D : ℕ} : Continuous (splitU : Vec (k+D) → Vec k) :=
  cg_matVec_continuous (coordFrame (k+D) k)ᵀ

theorem cg_splitZ_continuous {k D : ℕ} : Continuous (splitZ : Vec (k+D) → Vec D) := by
  unfold splitZ
  exact (PiLp.continuous_toLp 2 (fun _ : Fin D => ℝ)).comp
    (continuous_pi (fun i => PiLp.continuous_apply 2 (fun _ : Fin (k+D) => ℝ) (Fin.natAdd k i)))

set_option maxHeartbeats 800000 in
theorem cg_gauss_split_blocks (k D : ℕ) :
    (gauss (k+D)).map (fun x => (splitU x, splitZ x)) = (gauss k).prod (gauss D) := by
  let G := gaussianReal 0 1
  let s (x : Fin (k+D) → ℝ) : (Fin k → ℝ) × (Fin D → ℝ) :=
    (fun i => x (Fin.castAdd D i), fun i => x (Fin.natAdd k i))
  have hs : MeasurePreserving s (Measure.pi (fun _ : Fin (k+D) => G))
      ((Measure.pi (fun _ : Fin k => G)).prod (Measure.pi (fun _ : Fin D => G))) := by
    have h1 := measurePreserving_piCongrLeft (α := fun _ : Fin k ⊕ Fin D => ℝ)
      (fun _ => G) (finSumFinEquiv : Fin k ⊕ Fin D ≃ Fin (k+D)).symm
    have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin k ⊕ Fin D => ℝ) (fun _ => G)
    convert h2.comp h1 using 1
    funext x
    apply Prod.ext
    · funext i
      change x (Fin.castAdd D i) = MeasurableEquiv.piCongrLeft
        (fun _ : Fin k ⊕ Fin D => ℝ) (finSumFinEquiv : Fin k ⊕ Fin D ≃ Fin (k+D)).symm x (Sum.inl i)
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    · funext i
      change x (Fin.natAdd k i) = MeasurableEquiv.piCongrLeft
        (fun _ : Fin k ⊕ Fin D => ℝ) (finSumFinEquiv : Fin k ⊕ Fin D ≃ Fin (k+D)).symm x (Sum.inr i)
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  let to₁ := (WithLp.toLp 2 : (Fin k → ℝ) → Vec k)
  let to₂ := (WithLp.toLp 2 : (Fin D → ℝ) → Vec D)
  let to₀ := (WithLp.toLp 2 : (Fin (k+D) → ℝ) → Vec (k+D))
  have m₁ : Measurable to₁ := (PiLp.continuous_toLp 2 _).measurable
  have m₂ : Measurable to₂ := (PiLp.continuous_toLp 2 _).measurable
  have m₀ : Measurable to₀ := (PiLp.continuous_toLp 2 _).measurable
  have hm : Measurable (fun x : Vec (k+D) => (splitU x, splitZ x)) :=
    cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  calc
    _ = (Measure.pi (fun _ : Fin (k+D) => G)).map ((Prod.map to₁ to₂) ∘ s) := by
      have h := (map_pi_eq_stdGaussian (ι := Fin (k+D))).symm
      change ((gauss (k+D)).map (fun x => (splitU x, splitZ x))) = _
      rw [show gauss (k+D) = (Measure.pi (fun _ : Fin (k+D) => G)).map to₀ from h,
        Measure.map_map hm m₀]
      congr 1
      funext x
      apply Prod.ext
      · ext i
        exact cg_splitU_coord (to₀ x) i
      · rfl
    _ = ((Measure.pi (fun _ : Fin k => G)).prod (Measure.pi (fun _ : Fin D => G))).map
          (Prod.map to₁ to₂) := by
      rw [← Measure.map_map (m₁.prodMap m₂) hs.measurable, hs.map_eq]
    _ = _ := by
      rw [← Measure.map_prod_map _ _ m₁ m₂]
      exact congrArg₂ Measure.prod (map_pi_eq_stdGaussian (ι := Fin k))
        (map_pi_eq_stdGaussian (ι := Fin D))

theorem cg_hidden_coordinates_map {k D : ℕ} {V : Matrix (Fin D) (Fin k) ℝ}
    (hV : V ∈ stiefel D k) :
    (gauss (k+D)).map (fun x => (splitU x, matVec Vᵀ (splitZ x))) = (gauss k).prod (gauss k) := by
  have hm := cg_splitU_continuous (k := k) (D := D) |>.measurable.prodMk
    (cg_splitZ_continuous (k := k) (D := D)).measurable
  have hm' := (cg_matVec_continuous Vᵀ).measurable
  have H : (fun x : Vec (k+D) => (splitU (k := k) (D := D) x, matVec Vᵀ (splitZ x))) =
      Prod.map (id : Vec k → Vec k) (matVec Vᵀ) ∘
        (fun x : Vec (k+D) => (splitU x,splitZ x)) := rfl
  rw [H, ← Measure.map_map (measurable_id.prodMap hm') hm, cg_gauss_split_blocks,
      ← Measure.map_prod_map _ _ measurable_id hm', Measure.map_id, cg_gauss_frame_map hV]

end CondGeoVerif

end A3Source2

section A3Source3

open MeasureTheory ProjLikeRetr.Stiefel
open scoped Matrix MatrixOrder

namespace CondGeoVerif

theorem cg_sqrtGram_symm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (sqrtGram A)ᵀ = sqrtGram A := by
  have H := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Aᵀ * A))).isHermitian
  simpa [sqrtGram, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using H

noncomputable def cgHiddenFrame {k D : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin D) (Fin k) ℝ) : Matrix (Fin (k+D)) (Fin k) ℝ :=
  fun i j => Fin.addCases (fun a => A a j) (fun b => (V * sqrtGram A) b j) i

theorem cg_hiddenFrame_gram {k D : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin D) (Fin k) ℝ) :
    (cgHiddenFrame A V)ᵀ * cgHiddenFrame A V =
      Aᵀ * A + (V * sqrtGram A)ᵀ * (V * sqrtGram A) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
  rw [Fin.sum_univ_add]
  simp [cgHiddenFrame, Matrix.mul_apply]

theorem cg_hiddenFrame_stiefel {k D : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsContraction A) {V : Matrix (Fin D) (Fin k) ℝ}
    (hV : V ∈ stiefel D k) : cgHiddenFrame A V ∈ stiefel (k+D) k := by
  have ha : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ 1 - Aᵀ * A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hs : sqrtGram A * sqrtGram A = 1 - Aᵀ * A := CFC.sqrt_mul_sqrt_self _ ha
  have hv : Vᵀ * V = 1 := hV
  change (cgHiddenFrame A V)ᵀ * cgHiddenFrame A V = 1
  rw [cg_hiddenFrame_gram, Matrix.transpose_mul, cg_sqrtGram_symm]
  have heq : sqrtGram A * Vᵀ * (V * sqrtGram A) = sqrtGram A * (Vᵀ * V) * sqrtGram A := by
    simp only [Matrix.mul_assoc]
  rw [heq, hv, mul_one, hs]
  abel

theorem cg_hiddenFrame_prediction {k D : ℕ} (g : Vec k → Bool)
    (A : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin D) (Fin k) ℝ)
    (x : Vec (k+D)) : hiddenComp g A V x = frameRule g (cgHiddenFrame A V) x := by
  unfold hiddenComp frameRule
  congr 1
  rw [cg_matVec_mul, ← cg_sqrtGram_symm A, ← Matrix.transpose_mul]
  ext i
  change (∑ j : Fin k, A j i * splitU x j) +
    (∑ j : Fin D, (V * sqrtGram A) j i * splitZ x j) =
      ∑ j : Fin (k+D), cgHiddenFrame A V j i * x j
  rw [Fin.sum_univ_add]
  simp [cgHiddenFrame, cg_splitU_coord, splitZ]

theorem cg_hiddenComp_proper {k D : ℕ} {F : Set (Vec k → Bool)} {g : Vec k → Bool}
    (hg : g ∈ F) {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsContraction A)
    {V : Matrix (Fin D) (Fin k) ℝ} (hV : V ∈ stiefel D k) :
    hiddenComp g A V ∈ projClass F (k+D) :=
  ⟨g,hg,cgHiddenFrame A V,cg_hiddenFrame_stiefel hA hV,funext (cg_hiddenFrame_prediction g A V)⟩

end CondGeoVerif

end A3Source3

section A3Source4

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_labelLaw_error_real {d : ℕ} (P : Measure (Vec d × Bool))
    (h : Vec d → Bool) (p : Vec d → ℝ) (hP : IsLabelLaw P h p)
    (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) {A : Set (Vec d)}
    (hA : MeasurableSet A) :
    P.real {z | z.1 ∈ A ∧ z.2 ≠ h z.1} = ∫ x in A, p x ∂(gauss d) := by
  unfold Measure.real
  rw [hP.2 A hA, ← ofReal_integral_eq_lintegral_ofReal
    (cg_bounded_alloc_integrable hp hb).restrict
    (Filter.Eventually.of_forall fun x => (hb x).1)]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun x => (hb x).1))

theorem cg_native_labelLaw_risk {d : ℕ} (P : Measure (Vec d × Bool))
    (h : Vec d → Bool) (p : Vec d → ℝ) (hP : IsLabelLaw P h p)
    (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    risk P h = ∫ x, p x ∂(gauss d) := by
  have heq : {z : Vec d × Bool | h z.1 ≠ z.2} =
      {z | z.1 ∈ Set.univ ∧ z.2 ≠ h z.1} := by
    ext z; simp [ne_comm]
  unfold risk
  rw [heq]
  simpa [Measure.real] using cg_labelLaw_error_real P h p hP hp hb MeasurableSet.univ

theorem cg_native_paired_loss {d : ℕ} (P : Measure (Vec d × Bool))
    [IsProbabilityMeasure P] (h g : Vec d → Bool) (hm : Measurable h) (gm : Measurable g)
    (p : Vec d → ℝ) (hP : IsLabelLaw P h p)
    (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    risk P h - risk P g = ∫ x in {x | h x ≠ g x}, (2*p x-1) ∂(gauss d) := by
  let A : Set (Vec d) := {x | h x ≠ g x}
  have hA : MeasurableSet A := (measurableSet_eq_fun hm gm).compl
  let E : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 ≠ h z.1}
  let F : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 ≠ g z.1}
  let Common : Set (Vec d × Bool) := {z | z.1 ∉ A ∧ z.2 ≠ h z.1}
  have mE : MeasurableSet E := (measurable_fst hA).inter
    (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)).compl
  have mF : MeasurableSet F := (measurable_fst hA).inter
    (measurableSet_eq_fun measurable_snd (gm.comp measurable_fst)).compl
  have mC : MeasurableSet Common := (measurable_fst hA.compl).inter
    (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)).compl
  have hED : Disjoint E Common := Set.disjoint_left.mpr
    (fun z hz hc => hc.1 hz.1)
  have hFD : Disjoint F Common := Set.disjoint_left.mpr
    (fun z hz hc => hc.1 hz.1)
  have hEF : Disjoint E F := by
    refine Set.disjoint_left.mpr ?_
    intro z hz h' 
    have H : h z.1 ≠ g z.1 := hz.1
    have Hh : z.2 ≠ h z.1 := hz.2
    have Hg : z.2 ≠ g z.1 := h'.2
    cases a : z.2 <;> cases b : h z.1 <;> cases c : g z.1 <;> simp [a,b,c] at *
  have hU : E ∪ F = Prod.fst ⁻¹' A := by
    ext z
    constructor
    · exact fun hz => hz.elim (fun h => h.1) (fun h => h.1)
    · intro hz
      have hh : h z.1 ≠ g z.1 := hz
      by_cases he : z.2 = h z.1
      · exact Or.inr ⟨hz,he ▸ hh⟩
      · exact Or.inl ⟨hz,he⟩
  have hH : {z : Vec d × Bool | h z.1 ≠ z.2} = E ∪ Common := by
    ext z
    by_cases hz : z.1 ∈ A <;>
      simp [E, Common, hz, ne_comm]
  have hG : {z : Vec d × Bool | g z.1 ≠ z.2} = F ∪ Common := by
    ext z
    by_cases hz : z.1 ∈ A
    · simp [F, Common, hz, ne_comm]
    · have hEq : h z.1 = g z.1 := not_not.mp hz
      simp [F, Common, hz, hEq, ne_comm]
  have hadd : P.real E + P.real F = (gauss d).real A := by
    rw [← measureReal_union hEF mF, hU]
    unfold Measure.real
    rw [← Measure.map_apply measurable_fst hA, hP.1]
  have hInt : P.real E = ∫ x in A, p x ∂(gauss d) :=
    cg_labelLaw_error_real P h p hP hp hb hA
  dsimp [risk]
  change P.real {z | h z.1 ≠ z.2} - P.real {z | g z.1 ≠ z.2} = _
  rw [hH, hG, measureReal_union hED mC, measureReal_union hFD mC]
  change _ = ∫ x in A, 2 * p x - 1 ∂(gauss d)
  rw [integral_sub ((cg_bounded_alloc_integrable hp hb).restrict.const_mul 2) (integrable_const 1),
    integral_const_mul, setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  linarith

end CondGeoVerif

end A3Source4

section A3Source5

open Set MeasureTheory ProjLikeRetr.Stiefel
open scoped ENNReal Matrix
set_option maxHeartbeats 1000000

namespace CondGeoVerif

/-- **The alternative has a better comparator (B.2)** (Chen, *The Conditional Geometry of
Statistical Verification*, manuscript, October 2026, sha256 07a66d18…, §B.2, p.25 = PDF p.28;
family form, proof of Theorem A.5, p.23). Write `X = (U, Z)`, `Z ∼ N(0, I_D)`, `d = k + D`, let
`V ∈ ℝ^{D×k}` be orthonormal, `A` a contraction, `B = (I_k − AᵀA)^{1/2}`, and let `e` be a jointly
measurable allocation with `e(u, ·) ∈ E_j` for every `u` and gain `Γ = E[2eD_A − D_A] ≥ g` (B.1).
The alternative `P_V` has feature marginal `N(0, I_d)` and error probability `e(U, VᵀZ)` around
the anchor `h₀(U, Z) = f(U)`. Then `R_{P_V}(h₀) = η = R_Q(h₀)`, the competing function
`h_V(U, Z) = g(AᵀU + BVᵀZ)` belongs to the projection class, and the paired-risk identity gives
`R_{P_V}(h₀) − R_{P_V}(h_V) = Γ ≥ g` and `inf_{h ∈ H} R_{P_V}(h) ≤ η − g`.

**Formalization Note** The competitor rule `g'` and the class `H = H_{F,d}` for any family `F ∋ g'`
are those of the family form; the fixed-rule (B.2) is `g' = f`, `F = {f}`. The paper's gain floor
`g = γ/2` is the variable `gmin`. `P_V` and the anchor `Q` are given through their characterizing
property `IsLabelLaw`. -/
theorem eq_B_2 {k D : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f g' : Vec k → Bool) (hf : Measurable f) (hg' : Measurable g')
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : IsContraction A) (j : Fin 2)
    (e : Vec k → Vec k → ℝ) (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2))
    (heE : ∀ u, e u ∈ errorAllocs j η k) (gmin : ℝ) (hgain : gmin ≤ gainOf e f g' A)
    (V : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k)
    (Q : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (PV : ProbabilityMeasure (Vec (k + D) × Bool))
    (hPV : IsLabelLaw (PV : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (F : Set (Vec k → Bool)) (hg'F : g' ∈ F) :
    risk (PV : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) = η ∧
    risk (Q : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) = η ∧
    hiddenComp g' A V ∈ projClass F (k + D) ∧
    risk (PV : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) -
        risk (PV : Measure (Vec (k + D) × Bool)) (hiddenComp g' A V) = gainOf e f g' A ∧
    opt (PV : Measure (Vec (k + D) × Bool)) (projClass F (k + D)) ≤ η - gmin := by
  let proj (x : Vec (k+D)) : Vec k × Vec k := (splitU x, matVec Vᵀ (splitZ x))
  have hproj : Measurable proj := cg_splitU_continuous.measurable.prodMk
    ((cg_matVec_continuous Vᵀ).measurable.comp cg_splitZ_continuous.measurable)
  have hlaw : (gauss (k+D)).map proj = (gauss k).prod (gauss k) := cg_hidden_coordinates_map hV
  let base : Vec (k+D) → Bool := fun x => f (splitU x)
  let comp : Vec (k+D) → Bool := hiddenComp g' A V
  have hbase : Measurable base := hf.comp cg_splitU_continuous.measurable
  have hcomp : Measurable comp := by
    have H : comp = frameRule g' (cgHiddenFrame A V) :=
      funext (cg_hiddenFrame_prediction g' A V)
    rw [H]
    exact hg'.comp (cg_matVec_continuous _).measurable
  let PE : Vec (k+D) → ℝ := hiddenErr e V
  have hecomp : Measurable PE := he.comp hproj
  have heb (x : Vec (k+D)) : 0 ≤ PE x ∧ PE x ≤ 1 := (heE (proj x).1).2.1 (proj x).2
  have hPVη : risk (PV : Measure (Vec (k+D) × Bool)) base = η := by
    rw [cg_native_labelLaw_risk _ base PE hPV hecomp heb]
    change (∫ x, e (proj x).1 (proj x).2 ∂(gauss (k+D))) = η
    rw [← integral_map hproj.aemeasurable he.aestronglyMeasurable, hlaw]
    have hI : Integrable (fun p : Vec k × Vec k => e p.1 p.2) ((gauss k).prod (gauss k)) := by
      apply Integrable.of_bound he.aestronglyMeasurable 1
      filter_upwards [] with p
      rw [Real.norm_eq_abs, abs_of_nonneg ((heE p.1).2.1 p.2).1]
      exact ((heE p.1).2.1 p.2).2
    rw [integral_prod _ hI]
    simp_rw [fun u => (heE u).2.2.1]
    simp
  have hQη : risk (Q : Measure (Vec (k+D) × Bool)) base = η := by
    rw [cg_native_labelLaw_risk _ base (fun _ => η) hQ measurable_const
      (fun _ => ⟨hη0.le,by linarith⟩)]
    simp
  have hproper : comp ∈ projClass F (k+D) := cg_hiddenComp_proper hg'F hA hV
  have hgainEq : risk (PV : Measure (Vec (k+D) × Bool)) base -
      risk (PV : Measure (Vec (k+D) × Bool)) comp = gainOf e f g' A := by
    rw [cg_native_paired_loss _ base comp hbase hcomp PE hPV hecomp heb]
    let G (p : Vec k × Vec k) := (2 * e p.1 p.2 - 1) * ind (Dfga f g' A p.1 p.2)
    have hG : Measurable G :=
      ((measurable_const.mul he).sub measurable_const).mul
        (cg_ind_measurable.comp (cg_Dfga_joint f g' hf hg' A))
    have hA' : MeasurableSet {x | base x ≠ comp x} := (measurableSet_eq_fun hbase hcomp).compl
    rw [← integral_indicator hA']
    have hI : {x | base x ≠ comp x}.indicator (fun x => 2 * PE x - 1) =
        fun x => G (proj x) := by
      funext x
      have hh : Dfga f g' A (proj x).1 (proj x).2 = decide (comp x ≠ base x) := rfl
      have hpe : PE x = e (proj x).1 (proj x).2 := rfl
      by_cases h : base x = comp x
      · have hb : x ∉ {x | base x ≠ comp x} := fun hn => hn h
        have hD : Dfga f g' A (proj x).1 (proj x).2 = false := hh.trans (by simp only [← h, ne_self_iff_false, decide_false])
        rw [Set.indicator_of_notMem hb]
        change 0 = (2 * e (proj x).1 (proj x).2 - 1) * ind (Dfga f g' A (proj x).1 (proj x).2)
        rw [hD]
        simp [ind]
      · have hb : x ∈ {x | base x ≠ comp x} := h
        have hD : Dfga f g' A (proj x).1 (proj x).2 = true := hh.trans (decide_eq_true (Ne.symm h))
        rw [Set.indicator_of_mem hb]
        change 2 * PE x - 1 = (2 * e (proj x).1 (proj x).2 - 1) * ind (Dfga f g' A (proj x).1 (proj x).2)
        rw [hD, hpe]
        simp [ind]
    rw [hI, ← integral_map hproj.aemeasurable hG.aestronglyMeasurable, hlaw]
    rfl
  refine ⟨hPVη,hQη,hproper,hgainEq,?_⟩
  have hopt : opt (PV : Measure (Vec (k+D) × Bool)) (projClass F (k+D)) ≤
      risk (PV : Measure (Vec (k+D) × Bool)) comp := by
    unfold opt
    have hbounded : BddBelow (Set.range (fun h : projClass F (k+D) =>
        risk (PV : Measure (Vec (k+D) × Bool)) h.val)) :=
      ⟨0, fun x hx => by
        obtain ⟨h, hh⟩ := hx
        change (0 : ℝ) ≤ x
        rw [← hh]
        exact ENNReal.toReal_nonneg⟩
    exact ciInf_le hbounded ⟨comp,hproper⟩
  linarith only [hPVη,hgainEq,hopt,hgain]

end CondGeoVerif


end A3Source5
open MeasureTheory ProjLikeRetr.Stiefel CondGeoVerif
open scoped Matrix ENNReal NNReal Topology

theorem solution {k D : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f g' : Vec k → Bool) (hf : Measurable f) (hg' : Measurable g')
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : IsContraction A) (j : Fin 2)
    (e : Vec k → Vec k → ℝ) (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2))
    (heE : ∀ u, e u ∈ errorAllocs j η k) (gmin : ℝ) (hgain : gmin ≤ gainOf e f g' A)
    (V : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k)
    (Q : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (PV : ProbabilityMeasure (Vec (k + D) × Bool))
    (hPV : IsLabelLaw (PV : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (F : Set (Vec k → Bool)) (hg'F : g' ∈ F) :
    risk (PV : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) = η ∧
    risk (Q : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) = η ∧
    hiddenComp g' A V ∈ projClass F (k + D) ∧
    risk (PV : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) -
        risk (PV : Measure (Vec (k + D) × Bool)) (hiddenComp g' A V) = gainOf e f g' A ∧
    opt (PV : Measure (Vec (k + D) × Bool)) (projClass F (k + D)) ≤ η - gmin := by
  exact CondGeoVerif.eq_B_2 hk hη0 hη1 f g' hf hg' A hA j e he heE gmin hgain V hV Q hQ PV hPV F hg'F
#print axioms solution
