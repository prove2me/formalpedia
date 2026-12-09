-- Prove2me | solution 1 for CondGeoVerif.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T10:45:39.111818+00:00
-- url     : https://prove2.me/submissions/8b242bc0-8671-445f-91a9-a4a73d21e01a

import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Definitions.hex_23.hex_60.Def_CondGeoVerif_liftEnvelope
import Definitions.hex_1c.hex_a2.Def_CondGeoVerif_hiddenErr
import Definitions.hex_e6.hex_c0.Def_CondGeoVerif_projClass
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Definitions.hex_63.hex_95.Def_CondGeoVerif_risk
import Definitions.hex_b5.hex_74.Def_CondGeoVerif_Jprog
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Definitions.hex_02.hex_26.Def_CondGeoVerif_IsRotInvStiefelLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.GiryMonad
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Convex.Jensen
import Definitions.hex_99.hex_08.Def_CondGeoVerif_IVerifier
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Definitions.hex_36.hex_36.Def_CondGeoVerif_Mprog
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Compactness.Compact
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Isomorphisms
-- CGGaussianFrame
section CGSource0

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

end CGSource0

-- CGHiddenBlocks
section CGSource1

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

end CGSource1

-- CGLiftGeometry
section CGSource2

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_matVec_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x y : Vec n) :
    matVec A (x+y) = matVec A x + matVec A y := by
  ext i
  simp [matVec,Matrix.mulVec_add]

theorem cg_protocol_matVec_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x y : Vec n) :
    matVec A (x-y) = matVec A x - matVec A y := by
  ext i
  simp [matVec,Matrix.mulVec_sub]

theorem cg_protocol_matVec_add_matrix {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) :
    matVec (A+B) x = matVec A x + matVec B x := by
  ext i
  simp [matVec,Matrix.add_mulVec]

theorem cg_protocol_matVec_zero_matrix {m n : ℕ} (x : Vec n) :
    matVec (0:Matrix (Fin m) (Fin n) ℝ) x = 0 := by
  simp [matVec]

theorem cg_protocol_resid_project {d m r : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin d) (Fin r) ℝ) (hPN : Pᵀ*N = 0) (x : Vec d) :
    matVec Nᵀ (resid P x) = matVec Nᵀ x := by
  have H := congrArg Matrix.transpose hPN
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] at H
  rw [resid,cg_protocol_matVec_sub,cg_matVec_mul,H,cg_protocol_matVec_zero_matrix,sub_zero]

noncomputable def cg_joinFrames {d m r : ℕ}
    (P : Matrix (Fin d) (Fin m) ℝ) (N : Matrix (Fin d) (Fin r) ℝ) :
    Matrix (Fin d) (Fin (m+r)) ℝ :=
  fun i j => Fin.addCases (fun a => P i a) (fun b => N i b) j

theorem cg_protocol_join_gram {d m r : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin d) (Fin r) ℝ) (hP : P ∈ stiefel d m)
    (hN : N ∈ stiefel d r) (hPN : Pᵀ*N = 0) :
    cg_joinFrames P N ∈ stiefel d (m+r) := by
  classical
  have hPP : Pᵀ*P = 1 := hP
  have hNN : Nᵀ*N = 1 := hN
  have hNP := congrArg Matrix.transpose hPN
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] at hNP
  change (cg_joinFrames P N)ᵀ * cg_joinFrames P N = 1
  apply Matrix.ext
  intro i j
  change (∑ t, cg_joinFrames P N t i * cg_joinFrames P N t j) =
    (1 : Matrix (Fin (m+r)) (Fin (m+r)) ℝ) i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    · have h : (Pᵀ*P) a b = (1 : Matrix (Fin m) (Fin m) ℝ) a b := congrArg (fun V => V a b) hPP
      simpa [cg_joinFrames,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using h
    · have h : (Pᵀ*N) a b = (0 : Matrix (Fin m) (Fin r) ℝ) a b := congrArg (fun V => V a b) hPN
      simpa [cg_joinFrames,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Fin.ext_iff,show ¬ a.val = m + b.val by omega] using h
  · refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    · have h : (Nᵀ*P) a b = (0 : Matrix (Fin r) (Fin m) ℝ) a b := congrArg (fun V => V a b) hNP
      simpa [cg_joinFrames,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Fin.ext_iff,show ¬ m + a.val = b.val by omega] using h
    · have h : (Nᵀ*N) a b = (1 : Matrix (Fin r) (Fin r) ℝ) a b := congrArg (fun V => V a b) hNN
      simpa [cg_joinFrames,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using h

theorem cg_protocol_join_values {d m r : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin d) (Fin r) ℝ) (x : Vec d) :
    (splitU (matVec (cg_joinFrames P N)ᵀ x), splitZ (matVec (cg_joinFrames P N)ᵀ x)) =
      (matVec Pᵀ x,matVec Nᵀ x) := by
  apply Prod.ext
  · ext i
    rw [cg_splitU_coord]
    change (∑ j, cg_joinFrames P N j (Fin.castAdd r i) * x j) = ∑ j,P j i*x j
    simp [cg_joinFrames]
  · ext i
    change (∑ j, cg_joinFrames P N j (Fin.natAdd m i) * x j) = ∑ j,N j i*x j
    simp [cg_joinFrames]

theorem cg_protocol_ortho_gauss_pair {d m r : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin d) (Fin r) ℝ) (hP : P ∈ stiefel d m)
    (hN : N ∈ stiefel d r) (hPN : Pᵀ*N = 0) :
    (gauss d).map (fun x => (revealed P x,matVec Nᵀ (resid P x))) =
      (gauss m).prod (gauss r) := by
  let V := cg_joinFrames P N
  have hj : V ∈ stiefel d (m+r) := cg_protocol_join_gram P N hP hN hPN
  have H : (fun x : Vec d => (revealed P x,matVec Nᵀ (resid P x))) =
      (fun p : Vec (m+r) => (splitU p,splitZ p)) ∘ matVec Vᵀ := by
    funext x
    rw [Function.comp_apply,cg_protocol_join_values,cg_protocol_resid_project P N hPN]
    rfl
  rw [H,← Measure.map_map
    (cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable)
    ((cg_matVec_continuous Vᵀ).measurable),cg_gauss_frame_map hj,cg_gauss_split_blocks]

theorem cg_protocol_lift_prediction {d m k r : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin d) (Fin r) ℝ) (hPN : Pᵀ*N = 0)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ) (f g : Vec k → Bool)
    (x : Vec d) :
    (condDisagree f g C R (revealed P x) (matVec Nᵀ (resid P x)) = true) ↔
      frameRule f (P * coordFrame m k) x ≠ frameRule g (P*C+N*R) x := by
  unfold condDisagree frameRule anchorCoords revealed
  rw [cg_protocol_resid_project P N hPN,cg_matVec_mul,cg_matVec_mul,cg_matVec_mul,
    Matrix.transpose_add,cg_protocol_matVec_add_matrix,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_mul]
  simp [ne_comm]

end CondGeoVerif
end CGSource2

-- CGAllocationCore
section CGSource3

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
end CGSource3

-- CGLabelLaw
section CGSource4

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

end CGSource4

-- CGLabelDensity
section CGSource5

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_labelLaw_success {d : ℕ} (P : Measure (Vec d × Bool))
    [IsProbabilityMeasure P] (h : Vec d → Bool) (hm : Measurable h)
    (p : Vec d → ℝ) (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hP : IsLabelLaw P h p) {A : Set (Vec d)} (hA : MeasurableSet A) :
    P {z | z.1 ∈ A ∧ z.2 = h z.1} =
      ∫⁻ x in A, ENNReal.ofReal (1 - p x) ∂(gauss d) := by
  let E : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 ≠ h z.1}
  let C : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 = h z.1}
  have hmC : MeasurableSet C := (measurable_fst hA).inter
    (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst))
  have hd : Disjoint E C := disjoint_left.mpr (fun z hz hc => hz.2 hc.2)
  have hc : E ∪ C = Prod.fst ⁻¹' A := by
    ext z
    constructor
    · exact fun hz => hz.elim (fun h => h.1) (fun h => h.1)
    · intro hz
      by_cases hh : z.2 = h z.1
      · exact Or.inr ⟨hz,hh⟩
      · exact Or.inl ⟨hz,hh⟩
  have heq : P E + P C = gauss d A := by
    rw [← measure_union hd hmC, hc, ← Measure.map_apply measurable_fst hA, hP.1]
  have hi : (∫⁻ x in A, ENNReal.ofReal (p x) ∂(gauss d)) +
      (∫⁻ x in A, ENNReal.ofReal (1-p x) ∂(gauss d)) = gauss d A := by
    have hAdd := lintegral_add_left (μ := (gauss d).restrict A)
      (f := fun x => ENNReal.ofReal (p x)) (ENNReal.measurable_ofReal.comp hp)
      (fun x => ENNReal.ofReal (1-p x))
    rw [← hAdd]
    have HH : (fun x => ENNReal.ofReal (p x) + ENNReal.ofReal (1-p x)) =
        fun _ => (1 : ℝ≥0∞) := by
      funext x
      rw [← ENNReal.ofReal_add (hb x).1 (sub_nonneg.mpr (hb x).2)]
      simp
    rw [HH, lintegral_const, Measure.restrict_apply_univ, one_mul]
  change P C = _
  apply (ENNReal.add_right_inj (a := P E) (measure_ne_top _ _)).mp
  rw [heq, show P E = _ from hP.2 A hA, hi]

noncomputable def cgWrongGraph {d : ℕ} (h : Vec d → Bool) (x : Vec d) : Vec d × Bool :=
  (x, !h x)

noncomputable def cgRightGraph {d : ℕ} (h : Vec d → Bool) (x : Vec d) : Vec d × Bool :=
  (x, h x)

theorem cg_graphs_measurable {d : ℕ} (h : Vec d → Bool) (hm : Measurable h) :
    Measurable (cgWrongGraph h) ∧ Measurable (cgRightGraph h) := by
  exact ⟨measurable_id.prodMk ((Measurable.of_discrete : Measurable Bool.not).comp hm),
    measurable_id.prodMk hm⟩

/-- Two measurable label graphs give a disjoint decomposition of the law. -/
theorem cg_labelLaw_graphs {d : ℕ} (P : Measure (Vec d × Bool))
    [IsProbabilityMeasure P] (h : Vec d → Bool) (hm : Measurable h)
    (p : Vec d → ℝ) (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hP : IsLabelLaw P h p) :
    P = ((gauss d).withDensity (fun x => ENNReal.ofReal (p x))).map (cgWrongGraph h) +
      ((gauss d).withDensity (fun x => ENNReal.ofReal (1-p x))).map (cgRightGraph h) := by
  have hmG := cg_graphs_measurable h hm
  ext S hS
  let A := cgWrongGraph h ⁻¹' S
  let B := cgRightGraph h ⁻¹' S
  have hA : MeasurableSet A := hmG.1 hS
  have hB : MeasurableSet B := hmG.2 hS
  let E : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 ≠ h z.1}
  let C : Set (Vec d × Bool) := {z | z.1 ∈ B ∧ z.2 = h z.1}
  have hd : Disjoint E C := disjoint_left.mpr (fun z hz hc => hz.2 hc.2)
  have hmC : MeasurableSet C := (measurable_fst hB).inter
    (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst))
  have wk (z : Vec d × Bool) (hz : z.2 ≠ h z.1) : cgWrongGraph h z.1 = z := by
    refine Prod.ext ?_ ?_
    · rfl
    change (!h z.1) = z.2
    cases ha : h z.1 <;> cases hy : z.2 <;> simp [ha, hy] at *
  have rt (z : Vec d × Bool) (hz : z.2 = h z.1) : cgRightGraph h z.1 = z :=
    Prod.ext rfl hz.symm
  have hpart : S = E ∪ C := by
    ext z
    constructor
    · intro hz
      by_cases hh : z.2 = h z.1
      · exact Or.inr ⟨show cgRightGraph h z.1 ∈ S by rwa [rt z hh],hh⟩
      · exact Or.inl ⟨show cgWrongGraph h z.1 ∈ S by rwa [wk z hh],hh⟩
    · intro hz
      rcases hz with hh | hh
      · have ho : cgWrongGraph h z.1 ∈ S := hh.1
        rwa [wk z hh.2] at ho
      · have ho : cgRightGraph h z.1 ∈ S := hh.1
        rwa [rt z hh.2] at ho
  have hSum : P S =
      (∫⁻ x in A, ENNReal.ofReal (p x) ∂(gauss d)) +
      (∫⁻ x in B, ENNReal.ofReal (1-p x) ∂(gauss d)) := by
    rw [hpart, measure_union hd hmC, show P E = _ from hP.2 A hA,
      show P C = _ from cg_labelLaw_success P h hm p hp hb hP hB]
  rw [hSum, Measure.add_apply, Measure.map_apply hmG.1 hS,
    Measure.map_apply hmG.2 hS, withDensity_apply _ hA, withDensity_apply _ hB]

end CondGeoVerif

end CGSource5

-- CGNormalizedAlloc
section CGSource6

open MeasureTheory ProbabilityTheory

namespace CondGeoVerif

theorem cg_normalized_alloc_measurable {k : ℕ} {η : ℝ} {e : Vec k → Vec k → ℝ}
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) :
    Measurable (fun p : Vec k × Vec k => normAlloc η e p.1 p.2) :=
  (he.sub_const _).div_const _

theorem cg_normalized_alloc_mean_zero {k : ℕ} {η : ℝ} {e : Vec k → Vec k → ℝ}
    (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k) :
    (∫ z, normAlloc η e u z ∂(gauss k)) = 0 := by
  unfold normAlloc
  rw [integral_div, integral_sub (cg_bounded_alloc_integrable he.1 he.2.1) (integrable_const _),
      he.2.2.1]
  simp

theorem cg_normalized_alloc_first_zero {k : ℕ} {η : ℝ} {e : Vec k → Vec k → ℝ}
    {u : Vec k} (he : e u ∈ errorAllocs 1 η k) (i : Fin k) :
    (∫ z, z i * normAlloc η e u z ∂(gauss k)) = 0 := by
  have hI : Integrable (fun z : Vec k => z i) (gauss k) := by
    let L : Vec k →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin k => ℝ) i
    exact L.integrable_comp IsGaussian.integrable_fun_id
  have hIe : Integrable (fun z : Vec k => z i * e u z) (gauss k) := by
    apply hI.mul_bdd he.1.aestronglyMeasurable (c := 1)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (he.2.1 x).1]
    exact (he.2.1 x).2
  have hh (z : Vec k) : z i * normAlloc η e u z =
      ((z i * e u z) - z i * η) / Real.sqrt (η*(1-η)) := by
    unfold normAlloc
    rw [← mul_div_assoc, mul_sub]
  simp_rw [hh]
  rw [integral_div, integral_sub hIe (hI.mul_const _), integral_mul_const,
      he.2.2.2 rfl i, cg_coordinate_mean]
  simp

/-- The standardized allocation has second moment at most one. -/
theorem cg_normalized_alloc_second_le_one {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {e : Vec k → Vec k → ℝ} (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k) :
    (∫ z, normAlloc η e u z ^ 2 ∂(gauss k)) ≤ 1 := by
  let c := Real.sqrt (η*(1-η))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c^2 = η*(1-η) := Real.sq_sqrt (by positivity)
  have hI := cg_bounded_alloc_integrable he.1 he.2.1
  have hsq : Integrable (fun z => (e u z - η)^2) (gauss k) := by
    apply Integrable.of_bound ((he.1.sub_const η).pow_const 2).aestronglyMeasurable 1
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb := he.2.1 z
    have H : |e u z - η| ≤ 1 := abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) H 2).trans_eq (by norm_num)
  have hupper : (∫ z, (e u z - η)^2 ∂(gauss k)) ≤ η*(1-η) := by
    have hint : (∫ z, (1-2*η)*e u z + η^2 ∂(gauss k)) = η * (1-η) := by
      rw [integral_add (hI.const_mul _) (integrable_const _),
          integral_const_mul, he.2.2.1]
      simp
      ring
    rw [← hint]
    apply integral_mono hsq ((hI.const_mul _).add (integrable_const _))
    intro z
    have hh := mul_nonneg (he.2.1 z).1 (sub_nonneg.mpr (he.2.1 z).2)
    change (e u z - η)^2 ≤ (1-2*η)*e u z + η^2
    nlinarith
  change (∫ z, ((e u z - η) / c)^2 ∂(gauss k)) ≤ 1
  simp_rw [div_pow]
  rw [integral_div, hc2, div_le_one (by positivity)]
  exact hupper

end CondGeoVerif

end CGSource6

-- CGLikelihoodAlgebra
section CGSource7

namespace CondGeoVerif

/-- Two conditional binary likelihood ratios, averaged under the anchor law. -/
theorem cg_binary_likelihood_product (η e e' : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    η * (e / η) * (e' / η) +
      (1-η) * ((1-e) / (1-η)) * ((1-e') / (1-η)) =
        1 + (e-η)*(e'-η)/(η*(1-η)) := by
  have hh : (1 - η : ℝ) ≠ 0 := by linarith
  field_simp [hη0.ne', hh]
  <;> ring

theorem cg_binary_normalized_likelihood (η e e' : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    η * (e / η) * (e' / η) +
      (1-η) * ((1-e) / (1-η)) * ((1-e') / (1-η)) =
        1 + ((e-η)/Real.sqrt (η*(1-η))) * ((e'-η)/Real.sqrt (η*(1-η))) := by
  rw [cg_binary_likelihood_product η e e' hη0 hη1, div_mul_div_comm]
  congr 2
  rw [← pow_two, Real.sq_sqrt (by positivity)]

theorem cg_binary_likelihood_nonnegative (η e e' : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (he : 0 ≤ e ∧ e ≤ 1) (he' : 0 ≤ e' ∧ e' ≤ 1) :
    0 ≤ 1 + ((e-η)/Real.sqrt (η*(1-η))) * ((e'-η)/Real.sqrt (η*(1-η))) := by
  rw [← cg_binary_normalized_likelihood η e e' hη0 hη1]
  have h1 : 0 ≤ 1-η := by linarith
  have h2 : 0 ≤ 1-e := by linarith [he.2]
  have h3 : 0 ≤ 1-e' := by linarith [he'.2]
  exact add_nonneg
    (mul_nonneg (mul_nonneg hη0.le (div_nonneg he.1 hη0.le)) (div_nonneg he'.1 hη0.le))
    (mul_nonneg (mul_nonneg h1 (div_nonneg h2 h1)) (div_nonneg h3 h1))

end CondGeoVerif

end CGSource7

-- CGLikelihoodRatio
section CGSource8

open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 800000

namespace CondGeoVerif

theorem cg_withDensity_map_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext S hS
  rw [withDensity_apply _ hS, Measure.map_apply hf hS, withDensity_apply _ (hf hS),
    setLIntegral_map hS hg hf]
  rfl

noncomputable def cgLabelRatio {d : ℕ} (h : Vec d → Bool) (η : ℝ)
    (p : Vec d → ℝ) (z : Vec d × Bool) : ℝ :=
  if z.2 = h z.1 then (1 - p z.1) / (1 - η) else p z.1 / η

theorem cg_labelRatio_measurable {d : ℕ} {h : Vec d → Bool} (hm : Measurable h)
    {p : Vec d → ℝ} (hp : Measurable p) (η : ℝ) : Measurable (cgLabelRatio h η p) := by
  apply Measurable.ite (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst))
  · exact (measurable_const.sub (hp.comp measurable_fst)).div_const _
  · exact (hp.comp measurable_fst).div_const _

theorem cg_labelRatio_nonneg {d : ℕ} {h : Vec d → Bool} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {p : Vec d → ℝ} (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (z : Vec d × Bool) :
    0 ≤ cgLabelRatio h η p z := by
  unfold cgLabelRatio
  split
  · exact div_nonneg (sub_nonneg.mpr (hb _).2) (by linarith)
  · exact div_nonneg (hb _).1 hη0.le

theorem cg_ratio_error_graph {d : ℕ} (h : Vec d → Bool) (η : ℝ)
    (p : Vec d → ℝ) (x : Vec d) : cgLabelRatio h η p (cgWrongGraph h x) = p x / η := by
  unfold cgLabelRatio cgWrongGraph
  change (if (!h x) = h x then _ else _) = _
  cases hx : h x <;> simp [hx]

theorem cg_ratio_success_graph {d : ℕ} (h : Vec d → Bool) (η : ℝ)
    (p : Vec d → ℝ) (x : Vec d) : cgLabelRatio h η p (cgRightGraph h x) = (1-p x)/(1-η) := by
  simp [cgLabelRatio,cgRightGraph]

/-- Native labeled law has the explicit binary likelihood relative to the constant-noise anchor. -/
theorem cg_labelLaw_withDensity {d : ℕ} (Q P : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (h : Vec d → Bool) (hm : Measurable h)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (p : Vec d → ℝ) (hp : Measurable p)
    (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hQ : IsLabelLaw Q h (fun _ => η))
    (hP : IsLabelLaw P h p) :
    P = Q.withDensity (fun z => ENNReal.ofReal (cgLabelRatio h η p z)) := by
  let L : Vec d × Bool → ℝ≥0∞ := fun z => ENNReal.ofReal (cgLabelRatio h η p z)
  have hL : Measurable L := ENNReal.measurable_ofReal.comp (cg_labelRatio_measurable hm hp η)
  have hgraphs := cg_graphs_measurable h hm
  rw [cg_labelLaw_graphs Q h hm (fun _ => η) measurable_const (fun _ => ⟨hη0.le,hη1.le⟩) hQ,
    cg_labelLaw_graphs P h hm p hp hb hP, withDensity_add_measure,
    cg_withDensity_map_pullback _ hgraphs.1 hL,
    cg_withDensity_map_pullback _ hgraphs.2 hL]
  change _ =
    (((gauss d).withDensity (fun _ => ENNReal.ofReal η)).withDensity (L ∘ cgWrongGraph h)).map _ +
    (((gauss d).withDensity (fun _ => ENNReal.ofReal (1-η))).withDensity (L ∘ cgRightGraph h)).map _
  rw [← withDensity_mul _ measurable_const (hL.comp hgraphs.1),
      ← withDensity_mul _ measurable_const (hL.comp hgraphs.2)]
  have he : (fun _ : Vec d => ENNReal.ofReal η) * (L ∘ cgWrongGraph h) =
      fun x => ENNReal.ofReal (p x) := by
    funext x
    change ENNReal.ofReal η * ENNReal.ofReal (cgLabelRatio h η p (cgWrongGraph h x)) = _
    rw [cg_ratio_error_graph, ← ENNReal.ofReal_mul hη0.le]
    congr 1
    field_simp
  have hc : (fun _ : Vec d => ENNReal.ofReal (1-η)) * (L ∘ cgRightGraph h) =
      fun x => ENNReal.ofReal (1-p x) := by
    funext x
    have H : 0 < (1-η : ℝ) := by linarith
    change ENNReal.ofReal (1-η) * ENNReal.ofReal (cgLabelRatio h η p (cgRightGraph h x)) = _
    rw [cg_ratio_success_graph, ← ENNReal.ofReal_mul H.le]
    congr 1
    field_simp
  rw [he,hc]

theorem cg_labelLaw_rnDeriv {d : ℕ} (Q P : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (h : Vec d → Bool) (hm : Measurable h)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (p : Vec d → ℝ) (hp : Measurable p)
    (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hQ : IsLabelLaw Q h (fun _ => η))
    (hP : IsLabelLaw P h p) :
    (fun z => (P.rnDeriv Q z).toReal) =ᵐ[Q] cgLabelRatio h η p := by
  rw [cg_labelLaw_withDensity Q P h hm hη0 hη1 p hp hb hQ hP]
  have H : (Q.withDensity (fun z => ENNReal.ofReal (cgLabelRatio h η p z))).rnDeriv Q =ᵐ[Q]
      (fun z => ENNReal.ofReal (cgLabelRatio h η p z)) :=
    Measure.rnDeriv_withDensity Q
      (ENNReal.measurable_ofReal.comp (cg_labelRatio_measurable hm hp η))
  filter_upwards [H] with x hx
  rw [hx, ENNReal.toReal_ofReal (cg_labelRatio_nonneg hη0 hη1 hb x)]

end CondGeoVerif

end CGSource8

-- CGLikelihoodKernel
section CGSource9

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_label_integral {d : ℕ} (Q : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] (h : Vec d → Bool) (hm : Measurable h)
    (p : Vec d → ℝ) (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hQ : IsLabelLaw Q h p) (G : Vec d × Bool → ℝ) (hG : Measurable G)
    (hGi : Integrable G Q) :
    (∫ z, G z ∂Q) =
      (∫ x, p x * G (cgWrongGraph h x) ∂(gauss d)) +
      (∫ x, (1-p x) * G (cgRightGraph h x) ∂(gauss d)) := by
  let e (x : Vec d) := ENNReal.ofReal (p x)
  let c (x : Vec d) := ENNReal.ofReal (1-p x)
  let μe := ((gauss d).withDensity e).map (cgWrongGraph h)
  let μc := ((gauss d).withDensity c).map (cgRightGraph h)
  have he : Measurable e := ENNReal.measurable_ofReal.comp hp
  have hc : Measurable c := ENNReal.measurable_ofReal.comp (measurable_const.sub hp)
  have H : Q = μe + μc := cg_labelLaw_graphs Q h hm p hp hb hQ
  rw [H] at hGi ⊢
  rw [integral_add_measure hGi.left_of_add_measure hGi.right_of_add_measure]
  have hg := cg_graphs_measurable h hm
  change (∫ z, G z ∂μe) + (∫ z, G z ∂μc) = _
  unfold μe μc
  rw [integral_map hg.1.aemeasurable hG.aestronglyMeasurable,
    integral_map hg.2.aemeasurable hG.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul he (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hc (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [(show ∀ x, (e x).toReal = p x from fun x => ENNReal.toReal_ofReal (hb x).1),
    (show ∀ x, (c x).toReal = 1-p x from fun x => ENNReal.toReal_ofReal (sub_nonneg.mpr (hb x).2))]

theorem cg_labelRatio_le {d : ℕ} {h : Vec d → Bool} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {p : Vec d → ℝ} (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (z : Vec d × Bool) :
    cgLabelRatio h η p z ≤ 1/η + 1/(1-η) := by
  have hp := hb z.1
  have h1 : 0 < 1-η := by linarith
  unfold cgLabelRatio
  split
  · have hh := div_le_div_of_nonneg_right (show 1-p z.1 ≤ 1 by linarith [hp.1]) h1.le
    linarith [div_nonneg (show 0 ≤ (1 : ℝ) by norm_num) hη0.le]
  · have hh := div_le_div_of_nonneg_right hp.2 hη0.le
    linarith [div_nonneg (show 0 ≤ (1 : ℝ) by norm_num) h1.le]

set_option maxHeartbeats 800000 in
theorem cg_native_label_kernel {d : ℕ} (Q P P' : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : Vec d → Bool) (hm : Measurable h) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (p p' : Vec d → ℝ) (hp : Measurable p) (hp' : Measurable p')
    (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hb' : ∀ x, 0 ≤ p' x ∧ p' x ≤ 1)
    (hQ : IsLabelLaw Q h (fun _ => η)) (hP : IsLabelLaw P h p) (hP' : IsLabelLaw P' h p') :
    likKernel Q P P' =
        1 + ∫ x, ((p x-η)/Real.sqrt (η*(1-η))) * ((p' x-η)/Real.sqrt (η*(1-η))) ∂(gauss d) ∧
      0 ≤ likKernel Q P P' := by
  let G (z : Vec d × Bool) := cgLabelRatio h η p z * cgLabelRatio h η p' z
  let B : ℝ := 1/η + 1/(1-η)
  have hη : 0 < 1-η := by linarith
  have hB : 0 ≤ B := add_nonneg (div_nonneg zero_le_one hη0.le) (div_nonneg zero_le_one hη.le)
  have hG := (cg_labelRatio_measurable hm hp η).mul (cg_labelRatio_measurable hm hp' η)
  have hGm : Measurable G := hG
  have hG0 (z : Vec d × Bool) : 0 ≤ G z :=
    mul_nonneg (cg_labelRatio_nonneg hη0 hη1 hb z) (cg_labelRatio_nonneg hη0 hη1 hb' z)
  have hGb (z : Vec d × Bool) : G z ≤ B*B := by
    exact mul_le_mul (cg_labelRatio_le hη0 hη1 hb z) (cg_labelRatio_le hη0 hη1 hb' z)
      (cg_labelRatio_nonneg hη0 hη1 hb' z) hB
  have hGi : Integrable G Q := by
    apply Integrable.of_bound hGm.aestronglyMeasurable (B*B)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 z)]
    exact hGb z
  have he := cg_labelLaw_rnDeriv Q P h hm hη0 hη1 p hp hb hQ hP
  have hc := cg_labelLaw_rnDeriv Q P' h hm hη0 hη1 p' hp' hb' hQ hP'
  have hEQ : likKernel Q P P' = ∫ z, G z ∂Q :=
    integral_congr_ae (by filter_upwards [he,hc] with z h1 h2 using congrArg₂ (· * ·) h1 h2)
  rw [hEQ]
  refine ⟨?_, integral_nonneg hG0⟩
  rw [cg_label_integral Q h hm (fun _ => η) measurable_const (fun _ => ⟨hη0.le,hη1.le⟩) hQ G hGm hGi]
  have hh (f : Vec d → Vec d × Bool) (hf : Measurable f) (a : ℝ) (ha : 0 ≤ a) :
      Integrable (fun x => a * G (f x)) (gauss d) := by
    apply Integrable.of_bound (measurable_const.mul (hGm.comp hf)).aestronglyMeasurable (a*(B*B))
    filter_upwards [] with x
    change ‖a * G (f x)‖ ≤ a*(B*B)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha (hG0 (f x)))]
    exact mul_le_mul_of_nonneg_left (hGb (f x)) ha
  have hgraph := cg_graphs_measurable h hm
  rw [← integral_add (hh _ hgraph.1 η hη0.le) (hh _ hgraph.2 _ hη.le)]
  simp_rw [G, cg_ratio_error_graph, cg_ratio_success_graph]
  have hpoint (x : Vec d) :
      η * (p x / η * (p' x / η)) + (1-η)*((1-p x)/(1-η) * ((1-p' x)/(1-η))) =
      1 + (p x-η)/Real.sqrt (η*(1-η)) * ((p' x-η)/Real.sqrt (η*(1-η))) := by
    simpa only [mul_assoc] using cg_binary_normalized_likelihood η (p x) (p' x) hη0 hη1
  simp_rw [hpoint]
  have hprod : Integrable (fun x => (p x-η)/Real.sqrt (η*(1-η)) *
      ((p' x-η)/Real.sqrt (η*(1-η)))) (gauss d) := by
    have H := (hh _ hgraph.1 η hη0.le).add (hh _ hgraph.2 _ hη.le)
    have H' := H.sub (integrable_const (1 : ℝ))
    have HE : (fun x => η * G (cgWrongGraph h x) + (1-η)*G (cgRightGraph h x) - 1) =
        fun x => (p x-η)/Real.sqrt (η*(1-η)) * ((p' x-η)/Real.sqrt (η*(1-η))) := by
      funext x
      simp only [G, cg_ratio_error_graph, cg_ratio_success_graph, hpoint, add_sub_cancel_left]
    exact HE ▸ H'
  rw [integral_add (integrable_const _) hprod]
  simp

end CondGeoVerif

end CGSource9

-- CGProtocolLabelLaw
section CGSource10

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CondGeoVerif

noncomputable def cg_buildLabelLaw {d : ℕ} (h : Vec d → Bool) (p : Vec d → ℝ) :
    Measure (Vec d × Bool) :=
  ((gauss d).withDensity (fun x => ENNReal.ofReal (p x))).map (cgWrongGraph h) +
    ((gauss d).withDensity (fun x => ENNReal.ofReal (1-p x))).map (cgRightGraph h)

theorem cg_buildLabelLaw_law {d : ℕ} (h : Vec d → Bool) (hm : Measurable h)
    (p : Vec d → ℝ) (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    IsLabelLaw (cg_buildLabelLaw h p) h p := by
  obtain ⟨hl,hr⟩ := cg_graphs_measurable h hm
  let B := (gauss d).withDensity (fun x => ENNReal.ofReal (p x))
  let C := (gauss d).withDensity (fun x => ENNReal.ofReal (1-p x))
  have hs : B+C = gauss d := by
    change (gauss d).withDensity (fun x => ENNReal.ofReal (p x)) +
      (gauss d).withDensity (fun x => ENNReal.ofReal (1-p x)) = _
    have hp' : Measurable (fun x => ENNReal.ofReal (p x)) := ENNReal.measurable_ofReal.comp hp
    rw [← withDensity_add_left hp']
    have he : (fun x => ENNReal.ofReal (p x)) + (fun x => ENNReal.ofReal (1-p x)) = fun _ => 1 := by
      funext x
      change ENNReal.ofReal (p x) + ENNReal.ofReal (1-p x) = _
      rw [← ENNReal.ofReal_add (hb x).1 (sub_nonneg.mpr (hb x).2)]
      simp
    rw [he,show (fun _ : Vec d => (1:ℝ≥0∞)) = 1 from rfl,withDensity_one]
  constructor
  · change (B.map (cgWrongGraph h) + C.map (cgRightGraph h)).map Prod.fst = gauss d
    rw [Measure.map_add _ _ measurable_fst,Measure.map_map measurable_fst hl,Measure.map_map measurable_fst hr]
    change B.map id + C.map id = _
    simpa using hs
  · intro S hS
    let E : Set (Vec d × Bool) := {q | q.1 ∈ S ∧ q.2 ≠ h q.1}
    have hE : MeasurableSet E := (measurable_fst hS).inter
      (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)).compl
    change (B.map (cgWrongGraph h) + C.map (cgRightGraph h)) E = _
    rw [Measure.add_apply, Measure.map_apply hl hE, Measure.map_apply hr hE]
    have hB : cgWrongGraph h ⁻¹' E = S := by
      ext x
      change (x ∈ S ∧ (!h x) ≠ h x) ↔ _
      cases h x <;> simp
    have hC : cgRightGraph h ⁻¹' E = ∅ := by
      ext x
      change (x ∈ S ∧ h x ≠ h x) ↔ _
      simp
    rw [hB,hC,measure_empty,add_zero]
    exact withDensity_apply _ hS

noncomputable def cg_labelProbability {d : ℕ} (h : Vec d → Bool) (hm : Measurable h)
    (p : Vec d → ℝ) (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    ProbabilityMeasure (Vec d × Bool) := by
  let μ := cg_buildLabelLaw h p
  have H := (cg_buildLabelLaw_law h hm p hp hb).1
  refine ⟨μ,⟨?_⟩⟩
  change μ.map Prod.fst = gauss d at H
  have H' := congrFun (congrArg DFunLike.coe H) (univ : Set (Vec d))
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,show gauss d univ = 1 from measure_univ] at H'
  exact H'

theorem cg_label_null_risk_floor {d : ℕ} (Q : ProbabilityMeasure (Vec d × Bool))
    (h f : Vec d → Bool) (hh : Measurable h) (hf : Measurable f) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1/2)
    (hQ : IsLabelLaw (Q : Measure (Vec d × Bool)) h (fun _ => η)) :
    η ≤ risk (Q : Measure (Vec d × Bool)) f := by
  have hη : η ≤ 1 := by linarith
  have H := cg_native_paired_loss (Q : Measure (Vec d × Bool)) h f hh hf (fun _ => η)
    hQ measurable_const (fun _ => ⟨h0,hη⟩)
  have he := cg_native_labelLaw_risk _ h (fun _ => η) hQ measurable_const (fun _ => ⟨h0,hη⟩)
  simp at he
  rw [he] at H
  have hnon := integral_nonpos (μ := (gauss d).restrict {x | h x ≠ f x})
    (f := fun _ => 2*η-1) (fun _ => by change 2*η-1 ≤ 0; linarith)
  linarith

end CondGeoVerif
end CGSource10

-- CGHiddenFrame
section CGSource11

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

theorem cg_hiddenFrame_value {k D : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin D) (Fin k) ℝ)
    (x : Vec (k+D)) : matVec Aᵀ (splitU x) + matVec (sqrtGram A) (matVec Vᵀ (splitZ x)) =
      matVec (cgHiddenFrame A V)ᵀ x := by
  rw [cg_matVec_mul, ← cg_sqrtGram_symm A, ← Matrix.transpose_mul]
  ext i
  change (∑ j : Fin k, A j i * splitU x j) +
    (∑ j : Fin D, (V * sqrtGram A) j i * splitZ x j) =
      ∑ j : Fin (k+D), cgHiddenFrame A V j i * x j
  rw [Fin.sum_univ_add]
  simp [cgHiddenFrame, cg_splitU_coord, splitZ]

theorem cg_hiddenFrame_prediction {k D : ℕ} (g : Vec k → Bool)
    (A : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin D) (Fin k) ℝ)
    (x : Vec (k+D)) : hiddenComp g A V x = frameRule g (cgHiddenFrame A V) x := by
  unfold hiddenComp frameRule
  rw [cg_hiddenFrame_value]

theorem cg_hiddenComp_proper {k D : ℕ} {F : Set (Vec k → Bool)} {g : Vec k → Bool}
    (hg : g ∈ F) {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsContraction A)
    {V : Matrix (Fin D) (Fin k) ℝ} (hV : V ∈ stiefel D k) :
    hiddenComp g A V ∈ projClass F (k+D) :=
  ⟨g,hg,cgHiddenFrame A V,cg_hiddenFrame_stiefel hA hV,funext (cg_hiddenFrame_prediction g A V)⟩

end CondGeoVerif

end CGSource11

-- CGGaussianCovariance
section CGSource12

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_matVec_adjoint {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) (y : Vec m) :
    ⟪matVec W x,y⟫ = ⟪x, matVec Wᵀ y⟫ := by
  have H : Wᵀ.toEuclideanLin = W.toEuclideanLin.adjoint := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
  simpa only [Matrix.toEuclideanLin_apply, matVec] using
    (show ⟪W.toEuclideanLin x, y⟫ = ⟪x,Wᵀ.toEuclideanLin y⟫ by
      rw [H, LinearMap.adjoint_inner_right])

theorem cg_gauss_linear_char {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (y : Vec m) :
    charFun ((gauss n).map (matVec W)) y = charFun (gauss n) (matVec Wᵀ y) := by
  have hm := (cg_matVec_continuous W).measurable
  rw [charFun_apply, charFun_apply,
      integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  congr 1
  funext x
  rw [cg_matVec_adjoint]

theorem cg_gauss_linear_map_eq_of_gram {m n p : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin m) (Fin p) ℝ) (h : W * Wᵀ = V * Vᵀ) :
    (gauss n).map (matVec W) = (gauss p).map (matVec V) := by
  letI : IsProbabilityMeasure ((gauss n).map (matVec W)) :=
    Measure.isProbabilityMeasure_map (cg_matVec_continuous W).measurable.aemeasurable
  letI : IsProbabilityMeasure ((gauss p).map (matVec V)) :=
    Measure.isProbabilityMeasure_map (cg_matVec_continuous V).measurable.aemeasurable
  apply Measure.ext_of_charFun
  funext y
  rw [cg_gauss_linear_char, cg_gauss_linear_char, charFun_stdGaussian, charFun_stdGaussian]
  have hw : ‖matVec Wᵀ y‖ ^ 2 = ⟪y, matVec (W * Wᵀ) y⟫ := by
    rw [← real_inner_self_eq_norm_sq, cg_matVec_adjoint, Matrix.transpose_transpose, cg_matVec_mul]
  have hv : ‖matVec Vᵀ y‖ ^ 2 = ⟪y, matVec (V * Vᵀ) y⟫ := by
    rw [← real_inner_self_eq_norm_sq, cg_matVec_adjoint, Matrix.transpose_transpose, cg_matVec_mul]
  have hs : ‖matVec Wᵀ y‖ ^ 2 = ‖matVec Vᵀ y‖ ^ 2 := by rw [hw,hv,h]
  have he : ‖matVec Wᵀ y‖ = ‖matVec Vᵀ y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  rw [he]

/-- Concatenation of two frame matrices. -/
noncomputable def cgJoinCols {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ) :
    Matrix (Fin D) (Fin (k+k)) ℝ :=
  fun i j => Fin.addCases (fun a => V i a) (fun b => W i b) j

theorem cg_joinCols_gram_eq {D E k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (V' W' : Matrix (Fin E) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k)
    (hV' : V' ∈ stiefel E k) (hW' : W' ∈ stiefel E k)
    (h : Vᵀ * W = V'ᵀ * W') :
    (cgJoinCols V W)ᵀ * cgJoinCols V W = (cgJoinCols V' W')ᵀ * cgJoinCols V' W' := by
  have hVV : Vᵀ * V = 1 := hV
  have hWW : Wᵀ * W = 1 := hW
  have hVV' : V'ᵀ * V' = 1 := hV'
  have hWW' : W'ᵀ * W' = 1 := hW'
  have hrev : Wᵀ * V = W'ᵀ * V' := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose h
  ext i j
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
  · have hh := congrFun (congrFun (hVV.trans hVV'.symm) i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh
  · have hh := congrFun (congrFun h i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh
  · have hh := congrFun (congrFun hrev i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh
  · have hh := congrFun (congrFun (hWW.trans hWW'.symm) i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh

theorem cg_joinCols_split {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ) (z : Vec D) :
    (splitU (matVec (cgJoinCols V W)ᵀ z), splitZ (matVec (cgJoinCols V W)ᵀ z)) =
      (matVec Vᵀ z, matVec Wᵀ z) := by
  refine Prod.ext ?_ ?_
  · ext i
    rw [cg_splitU_coord]
    change (∑ j, cgJoinCols V W j (Fin.castAdd k i) * z j) = ∑ j, V j i * z j
    simp [cgJoinCols, -Fin.natAdd_eq_addNat]
  · ext i
    change (∑ j, cgJoinCols V W j (Fin.natAdd k i) * z j) = ∑ j, W j i * z j
    simp [cgJoinCols, -Fin.natAdd_eq_addNat]

theorem cg_gauss_joint_frames_of_cross {D E k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (V' W' : Matrix (Fin E) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k)
    (hV' : V' ∈ stiefel E k) (hW' : W' ∈ stiefel E k)
    (h : Vᵀ * W = V'ᵀ * W') :
    (gauss D).map (fun z => (matVec Vᵀ z,matVec Wᵀ z)) =
      (gauss E).map (fun z => (matVec V'ᵀ z,matVec W'ᵀ z)) := by
  have hCov : (cgJoinCols V W)ᵀ * ((cgJoinCols V W)ᵀ)ᵀ =
      (cgJoinCols V' W')ᵀ * ((cgJoinCols V' W')ᵀ)ᵀ := by
    simpa only [Matrix.transpose_transpose] using cg_joinCols_gram_eq V W V' W' hV hW hV' hW' h
  have h1 := cg_gauss_linear_map_eq_of_gram _ _ hCov
  let S (x : Vec (k+k)) : Vec k × Vec k := (splitU x, splitZ x)
  have hS : Measurable S := cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  have H := congrArg (Measure.map S) h1
  rw [Measure.map_map hS (cg_matVec_continuous _).measurable,
      Measure.map_map hS (cg_matVec_continuous _).measurable] at H
  have hL : S ∘ matVec (cgJoinCols V W)ᵀ = fun z => (matVec Vᵀ z, matVec Wᵀ z) :=
    funext (cg_joinCols_split V W)
  have hR : S ∘ matVec (cgJoinCols V' W')ᵀ = fun z => (matVec V'ᵀ z, matVec W'ᵀ z) :=
    funext (cg_joinCols_split V' W')
  rw [hL,hR] at H
  exact H

end CondGeoVerif

end CGSource12

-- CGFrameCorrelation
section CGSource13

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix MatrixOrder

namespace CondGeoVerif

theorem cg_corr_coord_stiefel {d k : ℕ} (h : k ≤ d) : coordFrame d k ∈ stiefel d k := by
  classical
  change (coordFrame d k)ᵀ * coordFrame d k = 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordFrame]
  by_cases hij : i = j
  · subst j
    have H (a : Fin d) : a.val = i.val ↔ a = Fin.castLE h i := by
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [H, Matrix.one_apply]
  · have H (a : Fin d) :
      ((if a.val = i.val then (1 : ℝ) else 0) * (if a.val = j.val then 1 else 0)) = 0 := by
      by_cases ha : a.val = i.val
      · have hb : a.val ≠ j.val := fun hb => hij (Fin.ext (ha.symm.trans hb))
        simp [ha, (show i.val ≠ j.val from fun h => hij (Fin.ext h))]
      · simp [ha]
    simp [H, Matrix.one_apply, hij]

theorem cg_frame_cross_contraction {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k) : IsContraction (Vᵀ * W) := by
  let R := Vᵀ * W
  let C := W - V * R
  have hv : Vᵀ * V = 1 := hV
  have hw : Wᵀ * W = 1 := hW
  have hc : Vᵀ * C = 0 := by
    unfold C
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hv, Matrix.one_mul, sub_self]
  have hct : Cᵀ * V = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hc
  have hWsplit : W = V * R + C := by dsimp [C]; abel
  have xcalc : Wᵀ * W = Rᵀ * R + Cᵀ * C := by
    calc
      Wᵀ * W = (V * R + C)ᵀ * (V * R + C) :=
        congrArg (fun M => Mᵀ * M) hWsplit
      _ = _ := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
          Matrix.mul_add, Matrix.mul_assoc Rᵀ Vᵀ (V*R),
          ← Matrix.mul_assoc Vᵀ V R, hv, Matrix.one_mul,
          Matrix.mul_assoc Rᵀ Vᵀ C, hc, Matrix.mul_zero,
          ← Matrix.mul_assoc Cᵀ V R, hct, Matrix.zero_mul, add_zero, zero_add]
  have heq : 1 - Rᵀ * R = Cᵀ * C := by
    rw [← hw, xcalc]
    abel
  change (1 - Rᵀ * R).PosSemidef
  rw [heq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self C

theorem cg_canonical_frame_cross {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) :
    (coordFrame (k+k) k)ᵀ * cgHiddenFrame R 1 = R := by
  classical
  apply Matrix.ext
  intro i j
  have H (a : Fin (k+k)) : a.val = i.val ↔ a = Fin.castAdd k i :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  change (∑ a : Fin (k+k), coordFrame (k+k) k a i * cgHiddenFrame R 1 a j) = R i j
  simp [coordFrame, H, cgHiddenFrame, ite_mul]

theorem cg_frame_pair_map {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k) :
    (gauss D).map (fun z => (matVec Vᵀ z,matVec Wᵀ z)) = corrPair (Vᵀ * W) := by
  let R := Vᵀ * W
  let U := coordFrame (k+k) k
  let H := cgHiddenFrame R (1 : Matrix (Fin k) (Fin k) ℝ)
  have hI : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ stiefel k k := by
    change (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1 = 1
    simp
  have hU : U ∈ stiefel (k+k) k := cg_corr_coord_stiefel (Nat.le_add_right k k)
  have hH : H ∈ stiefel (k+k) k := cg_hiddenFrame_stiefel (cg_frame_cross_contraction V W hV hW) hI
  have hCross : Vᵀ * W = Uᵀ * H := (cg_canonical_frame_cross R).symm
  have hPair := cg_gauss_joint_frames_of_cross V W U H hV hW hU hH hCross
  have fSplit : Measurable (fun x : Vec (k+k) => (splitU (k := k) x, splitZ (k := k) x)) :=
    cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  have hT : Measurable (fun p : Vec k × Vec k =>
      (p.1, matVec Rᵀ p.1 + matVec (sqrtGram R) p.2)) :=
    measurable_fst.prodMk (((cg_matVec_continuous Rᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous (sqrtGram R)).measurable.comp measurable_snd))
  have hg (x : Vec (k+k)) :
      matVec Rᵀ (splitU x) + matVec (sqrtGram R) (splitZ x) = matVec Hᵀ x := by
    simpa only [Matrix.transpose_one, matVec, Matrix.one_mulVec, WithLp.toLp_ofLp] using
      cg_hiddenFrame_value R (1 : Matrix (Fin k) (Fin k) ℝ) x
  change _ = corrPair R
  rw [hPair]
  unfold corrPair
  rw [← cg_gauss_split_blocks k k, Measure.map_map hT fSplit]
  have H' : (fun z : Vec (k+k) => (matVec Uᵀ z, matVec Hᵀ z)) =
      (fun p : Vec k × Vec k => (p.1, matVec Rᵀ p.1 + matVec (sqrtGram R) p.2)) ∘
        (fun x : Vec (k+k) => (splitU (k := k) x, splitZ (k := k) x)) := by
    funext z
    exact Prod.ext rfl (hg z).symm
  rw [H']

end CondGeoVerif

end CGSource13

-- CGChaosOrthogonality
section CGSource14

open MeasureTheory ProbabilityTheory

namespace CondGeoVerif

theorem cg_poly_orthogonality_low {k : ℕ} (j : Fin 2) (b : Vec k → ℝ)
    (hi : Integrable b (gauss k)) (h0 : (∫ x, b x ∂(gauss k)) = 0)
    (h1 : j = 1 → ∀ i : Fin k, Integrable (fun z => z i * b z) (gauss k) ∧
      (∫ z, z i * b z ∂(gauss k)) = 0)
    (q : MvPolynomial (Fin k) ℝ) (hq : q.totalDegree < (j : ℕ)+1) :
    (∫ z, b z * MvPolynomial.eval (fun i => z i) q ∂(gauss k)) = 0 := by
  classical
  let T (a : Fin k →₀ ℕ) (z : Vec k) :=
    b z * MvPolynomial.eval (fun i => z i) (MvPolynomial.monomial a (q.coeff a))
  have hT (a : Fin k →₀ ℕ) (ha : a ∈ q.support) :
      Integrable (T a) (gauss k) ∧ (∫ z, T a z ∂(gauss k)) = 0 := by
    have H : a.degree ≤ q.totalDegree := MvPolynomial.le_totalDegree ha
    by_cases hz : a.degree = 0
    · have ha' : a = 0 := (Finsupp.degree_eq_zero_iff a).mp hz
      have hEq : T a = fun z => b z * q.coeff a := by
        funext z; simp [T, MvPolynomial.eval_monomial, ha']
      rw [hEq, integral_mul_const, h0, zero_mul]
      exact ⟨hi.mul_const _, rfl⟩
    · have hJ : j = 1 := by
        have hj : (j : ℕ) < 2 := j.isLt
        apply Fin.ext
        change (j : ℕ) = 1
        omega
      have hd : a.degree = 1 := by
        have hj : (j : ℕ) < 2 := j.isLt
        omega
      obtain ⟨i, hi⟩ := (show a ∈ Set.range (fun i : Fin k => Finsupp.single i 1) by
        rw [Finsupp.range_single_one]; exact hd)
      have hEq : T a = fun z => (z i * b z) * q.coeff a := by
        funext z
        rw [← hi]
        dsimp only [T]
        rw [← MvPolynomial.C_mul_X_eq_monomial, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring
      rw [hEq, integral_mul_const, (h1 hJ i).2, zero_mul]
      exact ⟨(h1 hJ i).1.mul_const _, rfl⟩
  have heq (z : Vec k) : b z * MvPolynomial.eval (fun i => z i) q =
      ∑ a ∈ q.support, T a z := by
    have H := congrArg (MvPolynomial.eval (fun i => z i)) q.as_sum
    rw [map_sum] at H
    rw [H, Finset.mul_sum]
  simp_rw [heq]
  rw [integral_finsetSum _ (fun a ha => (hT a ha).1)]
  exact Finset.sum_eq_zero (fun a ha => (hT a ha).2)

theorem cg_normalized_low_orthogonality {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {e : Vec k → Vec k → ℝ} (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k)
    (q : MvPolynomial (Fin k) ℝ) (hq : q.totalDegree < (j : ℕ)+1) :
    (∫ z, normAlloc η e u z * MvPolynomial.eval (fun i => z i) q ∂(gauss k)) = 0 := by
  let B := normAlloc η e u
  have hI := cg_bounded_alloc_integrable he.1 he.2.1
  have hBI : Integrable B (gauss k) :=
    (hI.sub (integrable_const _)).div_const _
  refine cg_poly_orthogonality_low j B hBI (cg_normalized_alloc_mean_zero j he) ?_ q hq
  intro hj i
  have he1 : e u ∈ errorAllocs 1 η k := hj ▸ he
  refine ⟨?_, cg_normalized_alloc_first_zero he1 i⟩
  have hI : Integrable (fun z : Vec k => z i) (gauss k) := by
    let L : Vec k →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin k => ℝ) i
    exact L.integrable_comp IsGaussian.integrable_fun_id
  have hIe : Integrable (fun z : Vec k => z i * e u z) (gauss k) := by
    apply hI.mul_bdd he.1.aestronglyMeasurable (c := 1)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (he.2.1 x).1]
    exact (he.2.1 x).2
  have H (z : Vec k) : z i * B z =
      ((z i * e u z) - z i * η) / Real.sqrt (η*(1-η)) := by
    dsimp [B,normAlloc]
    rw [← mul_div_assoc, mul_sub]
  simp_rw [H]
  exact (hIe.sub (hI.mul_const _)).div_const _

theorem cg_normalized_memLp_two {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {e : Vec k → Vec k → ℝ} (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k) :
    MemLp (normAlloc η e u) 2 (gauss k) := by
  let c := Real.sqrt (η*(1-η))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hm : Measurable (normAlloc η e u) := (he.1.sub_const _).div_const _
  apply MemLp.of_bound hm.aestronglyMeasurable (1/c)
  filter_upwards [] with x
  change ‖(e u x - η)/c‖ ≤ 1/c
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hc.le]
  have hb := he.2.1 x
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩) hc.le

end CondGeoVerif


end CGSource14

-- CGChaosBoundary
section CGSource15

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix

namespace CondGeoVerif

theorem cg_corrPair_zero {k : ℕ} :
    corrPair (0 : Matrix (Fin k) (Fin k) ℝ) = (gauss k).prod (gauss k) := by
  have H : sqrtGram (0 : Matrix (Fin k) (Fin k) ℝ) = 1 := by simp [sqrtGram, CFC.sqrt_one]
  simpa [corrPair,H,matVec,Prod.mk.eta] using (Measure.map_id (μ := (gauss k).prod (gauss k)))

theorem cg_corrPair_centered_independent {k : ℕ} (b c : Vec k → ℝ)
    (hb : Integrable b (gauss k)) (hc : Integrable c (gauss k))
    (hmean : (∫ x, b x ∂(gauss k)) = 0) :
    (∫ p, b p.1 * c p.2 ∂(corrPair (0 : Matrix (Fin k) (Fin k) ℝ))) = 0 := by
  rw [cg_corrPair_zero, integral_prod_mul, hmean, zero_mul]

theorem cg_corrPair_fst {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) :
    (corrPair R).map Prod.fst = gauss k := by
  have hM : Measurable (fun p : Vec k × Vec k =>
      (p.1, matVec Rᵀ p.1 + matVec (sqrtGram R) p.2)) :=
    measurable_fst.prodMk (((cg_matVec_continuous Rᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous (sqrtGram R)).measurable.comp measurable_snd))
  unfold corrPair
  rw [Measure.map_map measurable_fst hM]
  change ((gauss k).prod (gauss k)).map Prod.fst = _
  simp

theorem cg_corrPair_snd {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (hR : IsContraction R) :
    (corrPair R).map Prod.snd = gauss k := by
  let V : Matrix (Fin k) (Fin k) ℝ := 1
  have hV : V ∈ stiefel k k := by change Vᵀ * V = 1; simp [V]
  let g (p : Vec k × Vec k) := matVec Rᵀ p.1 + matVec (sqrtGram R) p.2
  have hg : Measurable g :=
    ((cg_matVec_continuous Rᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous (sqrtGram R)).measurable.comp measurable_snd)
  let s (x : Vec (k+k)) : Vec k × Vec k := (splitU x, splitZ x)
  have hs : Measurable s := cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  have heq : g ∘ s = matVec (cgHiddenFrame R V)ᵀ := by
    funext x
    have H := cg_hiddenFrame_value R V x
    have H1 : matVec Vᵀ (splitZ x) = splitZ x := by simp [V,matVec]
    rw [H1] at H
    exact H
  unfold corrPair
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk hg)]
  change ((gauss k).prod (gauss k)).map g = _
  rw [← cg_gauss_split_blocks k k, Measure.map_map hg hs, heq,
    cg_gauss_frame_map (cg_hiddenFrame_stiefel hR hV)]

/-- Endpoint estimate for any correlation, including singular laws.
The interior improvement by the correlation norm requires chaos cancellation. -/
theorem cg_corrPair_cauchy {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (b c : Vec k → ℝ)
    (hb : MemLp b 2 (gauss k)) (hc : MemLp c 2 (gauss k)) :
    |∫ p, b p.1 * c p.2 ∂(corrPair R)| ≤
      Real.sqrt (∫ x, b x^2 ∂(gauss k)) * Real.sqrt (∫ x, c x^2 ∂(gauss k)) := by
  let Q := corrPair R
  let f (p : Vec k × Vec k) := b p.1
  let g (p : Vec k × Vec k) := c p.2
  have hfst : MeasurePreserving Prod.fst Q (gauss k) := ⟨measurable_fst, cg_corrPair_fst R⟩
  have hsnd : MeasurePreserving Prod.snd Q (gauss k) := ⟨measurable_snd, cg_corrPair_snd R hR⟩
  have hf : MemLp f 2 Q := hb.comp_measurePreserving hfst
  have hg : MemLp g 2 Q := hc.comp_measurePreserving hsnd
  have H := integral_mul_norm_le_Lp_mul_Lq (μ := Q) (f := f) (g := g) Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  have he1 : (∫ p, f p^2 ∂Q) = ∫ x, b x^2 ∂(gauss k) := by
    change (∫ p, b p.1^2 ∂Q) = _
    have hm : AEStronglyMeasurable (fun x => b x^2) (Q.map Prod.fst) :=
      hfst.map_eq.symm ▸ hb.integrable_sq.aestronglyMeasurable
    rw [← integral_map hfst.measurable.aemeasurable hm, hfst.map_eq]
  have he2 : (∫ p, g p^2 ∂Q) = ∫ x, c x^2 ∂(gauss k) := by
    change (∫ p, c p.2^2 ∂Q) = _
    have hm : AEStronglyMeasurable (fun x => c x^2) (Q.map Prod.snd) :=
      hsnd.map_eq.symm ▸ hc.integrable_sq.aestronglyMeasurable
    rw [← integral_map hsnd.measurable.aemeasurable hm, hsnd.map_eq]
  change |∫ p, f p * g p ∂Q| ≤ _
  calc
    _ ≤ ∫ p, ‖f p‖ * ‖g p‖ ∂Q := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        (norm_integral_le_integral_norm (f := fun p => f p * g p) (μ := Q))
    _ ≤ _ := by
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow, he1, he2] using H

end CondGeoVerif


end CGSource15

-- CGFrameKernel
section CGSource16

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_normalized_abs_bound {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {e : Vec k → Vec k → ℝ} (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k) (z : Vec k) :
    |normAlloc η e u z| ≤ 1 / Real.sqrt (η*(1-η)) := by
  have hc : 0 < Real.sqrt (η*(1-η)) := by positivity
  unfold normAlloc
  rw [abs_div, abs_of_nonneg hc.le]
  have hb := he.2.1 z
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩) hc.le

theorem cg_hiddenErr_measurable {k D : ℕ} {e : Vec k → Vec k → ℝ}
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (V : Matrix (Fin D) (Fin k) ℝ) :
    Measurable (hiddenErr e V) :=
  he.comp (cg_splitU_continuous.measurable.prodMk
    ((cg_matVec_continuous Vᵀ).measurable.comp cg_splitZ_continuous.measurable))

set_option maxHeartbeats 900000 in
theorem cg_hidden_kernel_equalities {k D : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (f : Vec k → Bool) (hf : Measurable f) (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (Q PV PW : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k+D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (V W : Matrix (Fin D) (Fin k) ℝ)
    (hPV : IsLabelLaw (PV : Measure (Vec (k+D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (hPW : IsLabelLaw (PW : Measure (Vec (k+D) × Bool)) (fun x => f (splitU x)) (hiddenErr e W)) :
    let a : ℝ := 1 - 2*η
    let Δ : Matrix (Fin D) (Fin k) ℝ → Vec (k+D) → ℝ := fun V' x =>
      sgn (f (splitU x)) * (1 - 2 * hiddenErr e V' x) - a * sgn (f (splitU x))
    let K := likKernel (Q : Measure (Vec (k+D) × Bool)) (PV : Measure (Vec (k+D) × Bool))
      (PW : Measure (Vec (k+D) × Bool))
    K = 1 + (∫ x, Δ V x * Δ W x ∂(gauss (k+D))) / (1 - a^2) ∧
    K = 1 + ∫ u, ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z)
      ∂(gauss D) ∂(gauss k) ∧
    0 ≤ K := by
  intro a Δ K
  let c := Real.sqrt (η*(1-η))
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : c^2 = η*(1-η) := Real.sq_sqrt (by positivity)
  have heB (S : Matrix (Fin D) (Fin k) ℝ) (x : Vec (k+D)) :
      0 ≤ hiddenErr e S x ∧ hiddenErr e S x ≤ 1 :=
    (heE (splitU x)).2.1 _
  let bV (x : Vec (k+D)) := (hiddenErr e V x-η)/c
  let bW (x : Vec (k+D)) := (hiddenErr e W x-η)/c
  obtain ⟨hK,hK0⟩ := cg_native_label_kernel (Q : Measure (Vec (k+D) × Bool))
    (PV : Measure (Vec (k+D) × Bool)) (PW : Measure (Vec (k+D) × Bool))
    (fun x => f (splitU x)) (hf.comp cg_splitU_continuous.measurable)
    hη0 hη1 (hiddenErr e V) (hiddenErr e W) (cg_hiddenErr_measurable he V)
    (cg_hiddenErr_measurable he W) (heB V) (heB W) hQ hPV hPW
  change K = 1 + ∫ x, bV x * bW x ∂(gauss (k+D)) at hK
  refine ⟨?_,?_,hK0⟩
  · have hden : 1 - a^2 = 4*c^2 := by rw [hc2]; dsimp [a]; ring
    have H (x : Vec (k+D)) : Δ V x * Δ W x = (4*c^2) * (bV x * bW x) := by
      have hh : sgn (f (splitU x)) ^ 2 = 1 := by cases f (splitU x) <;> norm_num [sgn]
      have hΔ (S : Matrix (Fin D) (Fin k) ℝ) : Δ S x =
          -2 * sgn (f (splitU x)) * (hiddenErr e S x - η) := by dsimp [Δ,a]; ring
      rw [hΔ V, hΔ W]
      dsimp [bV,bW]
      calc
        _ = 4 * sgn (f (splitU x))^2 * ((hiddenErr e V x-η)*(hiddenErr e W x-η)) := by ring
        _ = _ := by rw [hh]; field_simp [hc.ne'] <;> ring
    simp_rw [H]
    rw [integral_const_mul, hden]
    have hn : (4*c^2 : ℝ) ≠ 0 := by positivity
    rw [mul_comm (4*c^2), mul_div_cancel_right₀ _ hn]
    exact hK
  · let G (p : Vec k × Vec D) :=
      normAlloc η e p.1 (matVec Vᵀ p.2) * normAlloc η e p.1 (matVec Wᵀ p.2)
    have hG : Measurable G := by
      exact ((cg_normalized_alloc_measurable he).comp (measurable_fst.prodMk
        ((cg_matVec_continuous Vᵀ).measurable.comp measurable_snd))).mul
        ((cg_normalized_alloc_measurable he).comp (measurable_fst.prodMk
          ((cg_matVec_continuous Wᵀ).measurable.comp measurable_snd)))
    have hGi : Integrable G ((gauss k).prod (gauss D)) := by
      apply Integrable.of_bound hG.aestronglyMeasurable ((1/c)*(1/c))
      filter_upwards [] with p
      change |normAlloc η e p.1 (matVec Vᵀ p.2) * normAlloc η e p.1 (matVec Wᵀ p.2)| ≤ _
      rw [abs_mul]
      exact mul_le_mul (cg_normalized_abs_bound hη0 hη1 j (heE p.1) _)
        (cg_normalized_abs_bound hη0 hη1 j (heE p.1) _) (abs_nonneg _) (by positivity)
    have hs : Measurable (fun x : Vec (k+D) => (splitU x, splitZ x)) :=
      cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
    have H : (∫ x, bV x * bW x ∂(gauss (k+D))) = ∫ p, G p ∂((gauss k).prod (gauss D)) := by
      change (∫ x, G (splitU x, splitZ x) ∂(gauss (k+D))) = _
      rw [← integral_map hs.aemeasurable hG.aestronglyMeasurable, cg_gauss_split_blocks]
    rw [hK,H,integral_prod _ hGi]

end CondGeoVerif

end CGSource16

-- CGDensityProducts
section CGSource17

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace CondGeoVerif

theorem cg_lintegral_ofReal_finite_product {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)] (f : I → X → ℝ)
    (hf : ∀ i, Measurable (f i)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i x, 0 ≤ f i x ∧ f i x ≤ B) :
    (∫⁻ x, ENNReal.ofReal (∏ i, f i (x i)) ∂Measure.pi μ) =
      ∏ i, (∫⁻ x, ENNReal.ofReal (f i x) ∂(μ i)) := by
  classical
  have hb' (i : I) : Integrable (f i) (μ i) := by
    apply Integrable.of_bound (hf i).aestronglyMeasurable B
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hb i x).1]
    exact (hb i x).2
  have hP : Integrable (fun x => ∏ i, f i (x i)) (Measure.pi μ) := by
    apply Integrable.of_bound (Finset.measurable_prod _ (fun i _ =>
      (hf i).comp (measurable_pi_apply i))).aestronglyMeasurable (B^Fintype.card I)
    filter_upwards [] with x
    have H : 0 ≤ ∏ i, f i (x i) := Finset.prod_nonneg (fun i _ => (hb i _).1)
    change ‖∏ i, f i (x i)‖ ≤ B ^ Fintype.card I
    rw [Real.norm_eq_abs,abs_of_nonneg H]
    calc
      _ ≤ ∏ _ : I, B := Finset.prod_le_prod (fun i _ => (hb i _).1) (fun i _ => (hb i _).2)
      _ = _ := by simp
  rw [← ofReal_integral_eq_lintegral_ofReal hP
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg (fun i _ => (hb i _).1)),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => (hb i x).1))]
  exact Finset.prod_congr rfl (fun i _ =>
    ofReal_integral_eq_lintegral_ofReal (hb' i) (Filter.Eventually.of_forall fun x => (hb i x).1))

theorem cg_pi_withDensity_real {X I : Type*} [MeasurableSpace X] [Fintype I]
    (Q P : Measure X) [IsFiniteMeasure Q] [IsFiniteMeasure P]
    (L : X → ℝ) (hL : Measurable L) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, 0 ≤ L x ∧ L x ≤ B) (hP : P = Q.withDensity (fun x => ENNReal.ofReal (L x))) :
    Measure.pi (fun _ : I => P) =
      (Measure.pi (fun _ : I => Q)).withDensity (fun xs => ENNReal.ofReal (∏ i, L (xs i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  rw [cg_lintegral_ofReal_finite_product (fun i => Q.restrict (s i)) (fun _ => L)
      (fun _ => hL) hB (fun _ => hb)]
  simp_rw [hP]
  exact Finset.prod_congr rfl (fun i _ => (withDensity_apply _ (hs i)).symm)

/-- A mixture of explicit densities has the integrated density. -/
theorem cg_bind_withDensity {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) (Q : Measure X) [SFinite ν] [SFinite Q]
    (f : U × X → ℝ≥0∞) (hf : Measurable f) :
    ν.bind (fun u => Q.withDensity (fun x => f (u,x))) =
      Q.withDensity (fun x => ∫⁻ u, f (u,x) ∂ν) := by
  have hme : Measurable (fun u => Q.withDensity (fun x => f (u,x))) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [withDensity_apply _ hS]
    exact hf.lintegral_prod_right' (ν := Q.restrict S)
  ext S hS
  rw [Measure.bind_apply hS hme.aemeasurable, withDensity_apply _ hS]
  simp_rw [withDensity_apply _ hS]
  exact lintegral_lintegral_swap (μ := ν) (ν := Q.restrict S) hf.aemeasurable

end CondGeoVerif

end CGSource17

-- CGDensityMixture
section CGSource18

open MeasureTheory Set
open scoped ENNReal BigOperators

set_option maxHeartbeats 280000

namespace CondGeoVerif

section

variable {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]

noncomputable def cgSampleDensity (g : U × X → ℝ) (n : ℕ) (u : U) (x : Fin n → X) : ℝ :=
  ∏ i, g (u,x i)

theorem cgSampleDensity_measurable (g : U × X → ℝ) (hm : Measurable g) (n : ℕ) :
    Measurable (fun p : U × (Fin n → X) => cgSampleDensity g n p.1 p.2) := by
  unfold cgSampleDensity
  exact Finset.measurable_prod _ (fun i _ =>
    hm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem cgSampleDensity_bounded (g : U × X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B) (n : ℕ) (u : U) (xs : Fin n → X) :
    0 ≤ cgSampleDensity g n u xs ∧ cgSampleDensity g n u xs ≤ B^n := by
  unfold cgSampleDensity
  refine ⟨Finset.prod_nonneg (fun i _ => (hb (u,xs i)).1), ?_⟩
  have H := Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Fin n => B)
    (fun i _ => (hb (u,xs i)).1) (fun i _ => (hb (u,xs i)).2)
  simpa using H

noncomputable def cgMixtureDensity (ν : Measure U) (g : U × X → ℝ) (n : ℕ) (x : Fin n → X) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (cgSampleDensity g n u x) ∂ν

theorem cgMixtureDensity_measurable (ν : Measure U) [SFinite ν]
    (g : U × X → ℝ) (hm : Measurable g) (n : ℕ) :
    Measurable (cgMixtureDensity ν g n) :=
  (ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)).lintegral_prod_left'

theorem cgMixtureDensity_bound (ν : Measure U) [IsProbabilityMeasure ν]
    (g : U × X → ℝ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B)
    (n : ℕ) (x : Fin n → X) : cgMixtureDensity ν g n x ≤ ENNReal.ofReal (B^n) := by
  calc
    _ ≤ ∫⁻ _ : U, ENNReal.ofReal (B^n) ∂ν :=
      lintegral_mono (fun u => ENNReal.ofReal_le_ofReal (cgSampleDensity_bounded g hB hb n u x).2)
    _ = _ := by simp

theorem cg_sample_mixture_eq {P : U → Measure X} [∀ u, IsFiniteMeasure (P u)]
    (ν : Measure U) [IsProbabilityMeasure ν] (Q : Measure X) [IsProbabilityMeasure Q]
    (g : U × X → ℝ) (hm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B)
    (hP : ∀ᵐ u ∂ν, P u = Q.withDensity (fun x => ENNReal.ofReal (g (u,x)))) (n : ℕ) :
    ν.bind (fun u => Measure.pi (fun _ : Fin n => P u)) =
      (Measure.pi (fun _ : Fin n => Q)).withDensity (cgMixtureDensity ν g n) := by
  have heq : (fun u => Measure.pi (fun _ : Fin n => P u)) =ᵐ[ν]
      (fun u => (Measure.pi (fun _ : Fin n => Q)).withDensity
        (fun x => ENNReal.ofReal (cgSampleDensity g n u x))) := by
    filter_upwards [hP] with u hu
    exact cg_pi_withDensity_real Q (P u) (fun x => g (u,x))
      (hm.comp (measurable_const.prodMk measurable_id)) hB (fun x => hb (u,x)) hu
  let Qn := Measure.pi (fun _ : Fin n => Q)
  let F : U × (Fin n → X) → ℝ≥0∞ := fun z => ENNReal.ofReal (cgSampleDensity g n z.1 z.2)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)
  calc
    _ = ν.bind (fun u => Qn.withDensity (fun x => F (u,x))) := Measure.bind_congr_right heq
    _ = _ := cg_bind_withDensity ν Qn F hF

/-- The nonnegative second moment of the mixture density is the moment of
two independent latent states and n independent observations. -/
theorem cg_sample_mixture_cross_moment (ν : Measure U) [IsProbabilityMeasure ν]
    (Q : Measure X) [IsProbabilityMeasure Q]
    (g : U × X → ℝ) (hm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B) (n : ℕ) :
    (∫⁻ x, (cgMixtureDensity ν g n x)^2 ∂(Measure.pi (fun _ : Fin n => Q))) =
      ∫⁻ q, (∫⁻ x, ENNReal.ofReal (g (q.1,x)*g (q.2,x)) ∂Q)^n ∂(ν.prod ν) := by
  let Qn := Measure.pi (fun _ : Fin n => Q)
  let F (z : (Fin n → X) × (U × U)) := ENNReal.ofReal (cgSampleDensity g n z.2.1 z.1) *
    ENNReal.ofReal (cgSampleDensity g n z.2.2 z.1)
  have hF : Measurable F := by
    have H := ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)
    exact (H.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
      (H.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  have he (xs : Fin n → X) : cgMixtureDensity ν g n xs ^2 =
      ∫⁻ q, F (xs,q) ∂(ν.prod ν) := by
    have hh : Measurable (fun u => ENNReal.ofReal (cgSampleDensity g n u xs)) :=
      (ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)).comp
        (measurable_id.prodMk measurable_const)
    rw [show (fun q => F (xs,q)) = fun q => ENNReal.ofReal (cgSampleDensity g n q.1 xs) *
        ENNReal.ofReal (cgSampleDensity g n q.2 xs) from rfl, lintegral_prod_mul hh.aemeasurable hh.aemeasurable]
    rw [pow_two]
    rfl
  change (∫⁻ x, (cgMixtureDensity ν g n x)^2 ∂Qn) = _
  rw [lintegral_congr he]
  have hswap := lintegral_lintegral_swap (μ := Qn) (ν := ν.prod ν)
    (f := fun xs q => F (xs,q)) (by exact hF.aemeasurable)
  rw [hswap]
  apply lintegral_congr
  intro q
  let d (x : X) := g (q.1,x)*g (q.2,x)
  have hd : Measurable d :=
    (hm.comp (measurable_const.prodMk measurable_id)).mul
      (hm.comp (measurable_const.prodMk measurable_id))
  have hdb (x : X) : 0 ≤ d x ∧ d x ≤ B*B := by
    exact ⟨mul_nonneg (hb (q.1,x)).1 (hb (q.2,x)).1,
      mul_le_mul (hb (q.1,x)).2 (hb (q.2,x)).2 (hb (q.2,x)).1 hB⟩
  have hh (xs : Fin n → X) : F (xs,q) = ENNReal.ofReal (∏ i, d (xs i)) := by
    unfold F cgSampleDensity d
    rw [Finset.prod_mul_distrib, ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => (hb _).1))]
  rw [lintegral_congr hh]
  rw [cg_lintegral_ofReal_finite_product (fun _ : Fin n => Q) (fun _ => d)
      (fun _ => hd) (mul_nonneg hB hB) (fun _ => hdb)]
  simp [d]

end

end CondGeoVerif

end CGSource18

-- CGTVChi
section CGSource19

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_density_real_bounded {X : Type*} [MeasurableSpace X] {Q : Measure X}
    [IsProbabilityMeasure Q] {L : X → ℝ≥0∞} (hL : Measurable L) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, L x ≤ ENNReal.ofReal B) :
    (∀ x, L x ≠ ⊤) ∧ (∀ x, 0 ≤ (L x).toReal ∧ (L x).toReal ≤ B) ∧
      Integrable (fun x => (L x).toReal) Q := by
  have ht (x : X) : L x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb x)
  have hc (x : X) : 0 ≤ (L x).toReal ∧ (L x).toReal ≤ B := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    simpa [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb x)
  have hi : Integrable (fun x => (L x).toReal) Q := by
    apply Integrable.of_bound (ENNReal.measurable_toReal.comp hL).aestronglyMeasurable B
    filter_upwards [] with x
    change ‖(L x).toReal‖ ≤ B
    rw [Real.norm_eq_abs, abs_of_nonneg (hc x).1]
    exact (hc x).2
  exact ⟨ht,hc,hi⟩

theorem cg_density_integral_mass {X : Type*} [MeasurableSpace X] (Q P : Measure X)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {L : X → ℝ≥0∞} (hL : Measurable L)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, L x ≤ ENNReal.ofReal B) (hP : P = Q.withDensity L) :
    (∫ x, (L x).toReal ∂Q) = 1 := by
  obtain ⟨ht,hc,hi⟩ := cg_density_real_bounded (Q := Q) hL hB hb
  have H := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => (hc x).1)
  simp_rw [ENNReal.ofReal_toReal (ht _)] at H
  have hmass : (∫⁻ x, L x ∂Q) = 1 := by
    calc
      _ = Q.withDensity L univ := by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = 1 := by rw [← hP, measure_univ]
  rw [hmass,← ENNReal.ofReal_one] at H
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun x => (hc x).1)) zero_le_one).mp H

set_option maxHeartbeats 1000000 in
theorem cg_tv_le_half_sqrt_chi {X : Type*} [MeasurableSpace X] (Q P : Measure X)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {L : X → ℝ≥0∞} (hL : Measurable L)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, L x ≤ ENNReal.ofReal B) (hP : P = Q.withDensity L) :
    MarkovChainCLT.tvDist P Q ≤ (1/2) * Real.sqrt (chiSq P Q) := by
  obtain ⟨ht,hc,hi⟩ := cg_density_real_bounded (Q := Q) hL hB hb
  let l (x : X) := (L x).toReal
  let g (x : X) := l x - 1
  have hlm : Measurable l := ENNReal.measurable_toReal.comp hL
  have hmass : (∫ x, l x ∂Q) = 1 := cg_density_integral_mass Q P hL hB hb hP
  have hgi : Integrable g Q := hi.sub (integrable_const _)
  have hg0 : (∫ x, g x ∂Q) = 0 := by
    unfold g
    rw [integral_sub hi (integrable_const _), hmass]
    simp
  have hgsq : Integrable (fun x => g x^2) Q := by
    apply Integrable.of_bound ((hlm.sub_const _).pow_const 2).aestronglyMeasurable ((B+1)^2)
    filter_upwards [] with x
    change ‖g x^2‖ ≤ (B+1)^2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h := hc x
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩) 2
  have hgLp : MemLp g 2 Q := (memLp_two_iff_integrable_sq hgi.aestronglyMeasurable).mpr hgsq
  have hlLp : MemLp l 2 Q := by
    apply MemLp.of_bound hlm.aestronglyMeasurable B
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hc x).1]
    exact (hc x).2
  have hRn : (fun x => (P.rnDeriv Q x).toReal) =ᵐ[Q] l := by
    rw [hP]
    exact (Measure.rnDeriv_withDensity Q hL).mono (fun x hx => congrArg ENNReal.toReal hx)
  have hchi : chiSq P Q = ∫ x, g x^2 ∂Q := by
    unfold chiSq
    have H := integral_congr_ae (hRn.mono fun x hx => congrArg (fun y : ℝ => y^2) hx)
    rw [H]
    have hpoint (x : X) : g x^2 = (l x^2 - 2*l x)+1 := by dsimp [g]; ring
    simp_rw [hpoint]
    have him : Integrable l Q := hi
    change (∫ x, l x^2 ∂Q) - 1 =
      ∫ x, (((fun y => l y^2) - (fun y => 2 * l y)) x + (fun _ => (1:ℝ)) x) ∂Q
    rw [integral_add (hlLp.integrable_sq.sub (him.const_mul 2)) (integrable_const 1)]
    change _ = (∫ x, l x^2 - 2*l x ∂Q) + _
    rw [integral_sub hlLp.integrable_sq (him.const_mul 2)]
    rw [integral_const_mul, hmass]
    simp
    ring
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := Q) (f := g) (g := fun _ => (1:ℝ))
    Real.HolderConjugate.two_two (by simpa using hgLp) (memLp_const 1)
  have hCS : (∫ x, |g x| ∂Q) ≤ Real.sqrt (∫ x, g x^2 ∂Q) := by
    simpa only [Real.norm_eq_abs,abs_one,mul_one,Real.rpow_two,sq_abs,
      ← Real.sqrt_eq_rpow, integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,Real.sqrt_one,one_pow]
      using hholder
  unfold MarkovChainCLT.tvDist
  apply csSup_le
  · exact ⟨0,∅,MeasurableSet.empty,by simp⟩
  rintro r ⟨A,hA,rfl⟩
  have hAden : (P A).toReal = ∫ x in A, l x ∂Q := by
    rw [hP, withDensity_apply _ hA]
    change (∫⁻ x, L x ∂(Q.restrict A)).toReal = ∫ x, l x ∂(Q.restrict A)
    exact (integral_toReal hL.aemeasurable
      (Filter.Eventually.of_forall fun x => (ht x).lt_top)).symm
  have hAg : (P A).toReal - (Q A).toReal = ∫ x in A, g x ∂Q := by
    unfold g
    have hil : Integrable l (Q.restrict A) := hi.restrict
    rw [hAden, integral_sub hil (integrable_const _), setIntegral_const]
    simp [Measure.real]
  have hAc : (∫ x in Aᶜ, g x ∂Q) = -(∫ x in A, g x ∂Q) := by
    have H := integral_add_compl hA hgi
    linarith
  have h1 : |∫ x in A, g x ∂Q| ≤ ∫ x in A, |g x| ∂Q := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (f := g) (μ := Q.restrict A))
  have h2 : |∫ x in A, g x ∂Q| ≤ ∫ x in Aᶜ, |g x| ∂Q := by
    have H := norm_integral_le_integral_norm (f := g) (μ := Q.restrict Aᶜ)
    simpa only [Real.norm_eq_abs,hAc,abs_neg] using H
  have hh := integral_add_compl hA hgi.abs
  rw [hAg,hchi]
  linarith

end CondGeoVerif

end CGSource19

-- CGMixtureReal
section CGSource20

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

set_option maxHeartbeats 1500000 in
theorem cg_mixture_chi_real {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) [IsProbabilityMeasure ν] (Q : Measure X) [IsProbabilityMeasure Q]
    (g : U × X → ℝ) (hm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B) (n : ℕ) (Pn : Measure (Fin n → X))
    (hPn : Pn = (Measure.pi (fun _ : Fin n => Q)).withDensity (cgMixtureDensity ν g n)) :
    1 + chiSq Pn (Measure.pi (fun _ : Fin n => Q)) =
      ∫ q, (∫ x, g (q.1,x)*g (q.2,x) ∂Q)^n ∂(ν.prod ν) := by
  let Qn := Measure.pi (fun _ : Fin n => Q)
  let L := cgMixtureDensity ν g n
  let d (q : U × U) (x : X) := g (q.1,x)*g (q.2,x)
  let J (q : U × U) := ∫⁻ x, ENNReal.ofReal (d q x) ∂Q
  have hL : Measurable L := cgMixtureDensity_measurable ν g hm n
  have hLt (x : Fin n → X) : L x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cgMixtureDensity_bound ν g hB hb n x)
  have hd : Measurable (fun z : (U × U) × X => d z.1 z.2) :=
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hd0 (q : U × U) (x : X) : 0 ≤ d q x := mul_nonneg (hb _).1 (hb _).1
  have hdb (q : U × U) (x : X) : d q x ≤ B*B :=
    mul_le_mul (hb (q.1,x)).2 (hb (q.2,x)).2 (hb (q.2,x)).1 hB
  have hJ : Measurable J :=
    (ENNReal.measurable_ofReal.comp hd).lintegral_prod_right'
  have hJt (q : U × U) : J q ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (B*B)) ENNReal.ofReal_ne_top ?_
    calc
      _ ≤ ∫⁻ _ : X, ENNReal.ofReal (B*B) ∂Q :=
        lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hdb q x))
      _ = _ := by simp
  have heq (q : U × U) : (J q).toReal = ∫ x, d q x ∂Q := by
    have hm' : AEMeasurable (fun x => ENNReal.ofReal (d q x)) Q :=
      (ENNReal.measurable_ofReal.comp
        (hd.comp (measurable_const.prodMk measurable_id))).aemeasurable
    calc
      _ = ∫ x, (ENNReal.ofReal (d q x)).toReal ∂Q :=
        (integral_toReal hm' (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => ENNReal.toReal_ofReal (hd0 q x))
  have hre : (fun x => (Pn.rnDeriv Qn x).toReal ^ 2) =ᵐ[Qn] fun x => (L x).toReal ^ 2 := by
    rw [hPn]
    exact (Measure.rnDeriv_withDensity Qn hL).mono (fun x hx => congrArg (fun y : ℝ≥0∞ => y.toReal^2) hx)
  change 1 + chiSq Pn Qn = ∫ q, (∫ x, d q x ∂Q)^n ∂(ν.prod ν)
  unfold chiSq
  rw [integral_congr_ae hre]
  rw [show 1 + ((∫ x, (L x).toReal ^ 2 ∂Qn) - 1) = (∫ x, (L x).toReal ^ 2 ∂Qn) by ring]
  have H := congrArg ENNReal.toReal (cg_sample_mixture_cross_moment ν Q g hm hB hb n)
  change (∫⁻ x, L x^2 ∂Qn).toReal = (∫⁻ q, J q^n ∂(ν.prod ν)).toReal at H
  rw [← integral_toReal (hL.pow_const 2).aemeasurable
      (Filter.Eventually.of_forall fun x => (ENNReal.pow_ne_top (hLt x)).lt_top),
    ← integral_toReal (hJ.pow_const n).aemeasurable
      (Filter.Eventually.of_forall fun q => (ENNReal.pow_ne_top (hJt q)).lt_top)] at H
  simp_rw [ENNReal.toReal_pow, heq] at H
  exact H

end CondGeoVerif
end CGSource20

-- CGExactMixture
section CGSource21

open MeasureTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_joint_hiddenErr {k D : ℕ} {e : Vec k → Vec k → ℝ}
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) :
    Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Vec (k+D) => hiddenErr e p.1 p.2) := by
  refine he.comp ((cg_splitU_continuous.measurable.comp measurable_snd).prodMk ?_)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable.comp (measurable_pi_iff.mpr ?_)
  intro i
  change Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Vec (k+D) =>
    ∑ d : Fin D, p.1 d i * splitZ p.2 d)
  apply Finset.measurable_sum
  intro d hd
  have hm : Measurable (fun M : Matrix (Fin D) (Fin k) ℝ => M d i) := by
    change Measurable (fun M : Fin D → Fin k → ℝ => M d i)
    exact (measurable_pi_apply i).comp
      (measurable_pi_apply d : Measurable (fun M : Fin D → Fin k → ℝ => M d))
  have ha : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Vec (k+D) => p.1 d i) :=
    hm.comp measurable_fst
  have hb : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Vec (k+D) => splitZ p.2 d) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin D => ℝ) d).measurable.comp
      cg_splitZ_continuous.measurable).comp measurable_snd)
  exact ha.mul hb

theorem cg_joint_labelRatio {k D : ℕ} {e : Vec k → Vec k → ℝ}
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2))
    (h : Vec (k+D) → Bool) (hh : Measurable h) (η : ℝ) :
    Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × (Vec (k+D) × Bool) =>
      cgLabelRatio h η (hiddenErr e p.1) p.2) := by
  have H : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × (Vec (k+D) × Bool) =>
      hiddenErr e p.1 p.2.1) := (cg_joint_hiddenErr (D := D) he).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  unfold cgLabelRatio
  apply Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_snd)
    (hh.comp (measurable_fst.comp measurable_snd)))
  · exact (measurable_const.sub H).div_const _
  · exact H.div_const _

set_option maxHeartbeats 1500000 in
theorem cg_mixture_probability {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) [IsProbabilityMeasure ν] (Q : Measure X) [IsProbabilityMeasure Q]
    (P : U → Measure X) [∀ u, IsProbabilityMeasure (P u)]
    (g : U × X → ℝ) (hm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B)
    (hP : ∀ᵐ u ∂ν, P u = Q.withDensity (fun x => ENNReal.ofReal (g (u,x)))) (n : ℕ) :
    IsProbabilityMeasure (ν.bind (fun u => Measure.pi (fun _ : Fin n => P u))) := by
  let Qn := Measure.pi (fun _ : Fin n => Q)
  let d (u : U) := Qn.withDensity (fun x => ENNReal.ofReal (cgSampleDensity g n u x))
  have hd : Measurable d := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [d, withDensity_apply _ hS]
    exact (ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)).lintegral_prod_right'
  have heq : (fun u => Measure.pi (fun _ : Fin n => P u)) =ᵐ[ν] d := by
    filter_upwards [hP] with u hu
    exact cg_pi_withDensity_real Q (P u) (fun x => g (u,x))
      (hm.comp (measurable_const.prodMk measurable_id)) hB (fun x => hb (u,x)) hu
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (hd.aemeasurable.congr heq.symm)]
  calc
    _ = ∫⁻ _ : U, (1 : ℝ≥0∞) ∂ν := by simp
    _ = _ := by simp

theorem cg_kernel_measurable_ae {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) [IsProbabilityMeasure ν] (Q : Measure X) [IsProbabilityMeasure Q]
    (P : U → Measure X) (g : U × X → ℝ) (hm : Measurable g)
    (hg : ∀ z, 0 ≤ g z)
    (hP : ∀ᵐ u ∂ν, P u = Q.withDensity (fun x => ENNReal.ofReal (g (u,x)))) :
    AEMeasurable (fun z : U × U => likKernel Q (P z.1) (P z.2)) (ν.prod ν) := by
  let G (z : (U × U) × X) := g (z.1.1,z.2)*g (z.1.2,z.2)
  have hG : Measurable G :=
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  apply (hG.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable.aemeasurable.congr
  have ha : ∀ᵐ z : U × U ∂(ν.prod ν), P z.1 = Q.withDensity
      (fun x => ENNReal.ofReal (g (z.1,x))) := Measure.quasiMeasurePreserving_fst.ae hP
  have hb : ∀ᵐ z : U × U ∂(ν.prod ν), P z.2 = Q.withDensity
      (fun x => ENNReal.ofReal (g (z.2,x))) := Measure.quasiMeasurePreserving_snd.ae hP
  filter_upwards [ha,hb] with z h1 h2
  unfold likKernel
  rw [h1,h2]
  apply integral_congr_ae
  have H (u : U) : Measurable (fun x => ENNReal.ofReal (g (u,x))) :=
    (ENNReal.measurable_ofReal.comp hm).comp (measurable_const.prodMk measurable_id)
  filter_upwards [Measure.rnDeriv_withDensity Q (H z.1), Measure.rnDeriv_withDensity Q (H z.2)]
    with x h1 h2
  change _ = _ * _
  rw [h1,h2,ENNReal.toReal_ofReal (hg _),ENNReal.toReal_ofReal (hg _)]

set_option maxHeartbeats 700000 in
theorem cg_eq_B_5_first_two {k D : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f : Vec k → Bool) (hf : Measurable f) (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (Q : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (PV : Matrix (Fin D) (Fin k) ℝ → ProbabilityMeasure (Vec (k + D) × Bool))
    (hPV : ∀ V ∈ stiefel D k,
      IsLabelLaw (PV V : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) (n : ℕ) :
    let Pn := frameMixture (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
      (fun V => (PV V : Measure (Vec (k + D) × Bool))) n
    let Qn := Measure.pi (fun _ : Fin n => (Q : Measure (Vec (k + D) × Bool)))
    1 + chiSq Pn Qn = ∫ p, likKernel (Q : Measure (Vec (k + D) × Bool))
        (PV p.1 : Measure (Vec (k + D) × Bool)) (PV p.2 : Measure (Vec (k + D) × Bool)) ^ n
        ∂((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) ∧
    MarkovChainCLT.tvDist Pn Qn ≤ (1 / 2) * Real.sqrt (chiSq Pn Qn) ∧
    AEMeasurable (fun a : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
      likKernel (Q : Measure (Vec (k+D) × Bool)) (PV a.1 : Measure (Vec (k+D) × Bool)) (PV a.2 : Measure (Vec (k+D) × Bool)))
      ((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) := by
  intro Pn Qn
  let U := Matrix (Fin D) (Fin k) ℝ
  let X := Vec (k + D) × Bool
  let q : Measure X := Q
  let v : Measure U := ν
  let p (u : U) : Measure X := PV u
  letI : IsProbabilityMeasure q := Q.prop
  letI : IsProbabilityMeasure v := ν.prop
  letI (u : U) : IsProbabilityMeasure (p u) := (PV u).prop
  let h (x : Vec (k+D)) := f (splitU x)
  let g (z : U × X) := cgLabelRatio h η (hiddenErr e z.1) z.2
  let B : ℝ := 1/η + 1/(1-η)
  have heta : η < 1 := by linarith
  have hh : Measurable h := hf.comp cg_splitU_continuous.measurable
  have hm : Measurable g := cg_joint_labelRatio he h hh η
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have herr (u : U) (x : Vec (k+D)) : 0 ≤ hiddenErr e u x ∧ hiddenErr e u x ≤ 1 :=
    (heE (splitU x)).2.1 _
  have hb (z : U × X) : 0 ≤ g z ∧ g z ≤ B :=
    ⟨cg_labelRatio_nonneg hη0 heta (herr z.1) z.2,cg_labelRatio_le hη0 heta (herr z.1) z.2⟩
  have hs : ∀ᵐ u ∂v, u ∈ stiefel D k := ae_iff.mpr hν.1
  have hden (u : U) (hu : u ∈ stiefel D k) :
      p u = q.withDensity (fun x => ENNReal.ofReal (g (u,x))) :=
    cg_labelLaw_withDensity q (p u) h hh hη0 heta (hiddenErr e u)
      (cg_hiddenErr_measurable he u) (herr u) hQ (hPV u hu)
  have hae : ∀ᵐ u ∂v, p u = q.withDensity (fun x => ENNReal.ofReal (g (u,x))) :=
    hs.mono hden
  letI : IsProbabilityMeasure Pn := cg_mixture_probability v q p g hm hB hb hae n
  letI : IsProbabilityMeasure Qn := by dsimp [Qn]; infer_instance
  have hPn : Pn = Qn.withDensity (cgMixtureDensity v g n) :=
    cg_sample_mixture_eq v q g hm hB hb hae n
  refine ⟨?_, cg_tv_le_half_sqrt_chi Qn Pn (cgMixtureDensity_measurable v g hm n)
    (pow_nonneg hB _) (cgMixtureDensity_bound v g hB hb n) hPn,
      cg_kernel_measurable_ae v q p g hm (fun z => (hb z).1) hae⟩
  calc
    _ = ∫ a, (∫ x, g (a.1,x)*g (a.2,x) ∂q)^n ∂(v.prod v) :=
      cg_mixture_chi_real v q g hm hB hb n Pn hPn
    _ = _ := by
      apply integral_congr_ae
      have hleft : ∀ᵐ a : U × U ∂(v.prod v), a.1 ∈ stiefel D k :=
        Measure.quasiMeasurePreserving_fst.ae hs
      have hright : ∀ᵐ a : U × U ∂(v.prod v), a.2 ∈ stiefel D k :=
        Measure.quasiMeasurePreserving_snd.ae hs
      filter_upwards [hleft,hright] with a ha hb
      congr 1
      unfold likKernel
      apply integral_congr_ae
      have h1 := cg_labelLaw_rnDeriv q (p a.1) h hh hη0 heta (hiddenErr e a.1)
        (cg_hiddenErr_measurable he a.1) (herr a.1) hQ (hPV _ ha)
      have h2 := cg_labelLaw_rnDeriv q (p a.2) h hh hη0 heta (hiddenErr e a.2)
        (cg_hiddenErr_measurable he a.2) (herr a.2) hQ (hPV _ hb)
      filter_upwards [h1,h2] with x hx hy
      exact (congrArg₂ (· * ·) hx hy).symm

end CondGeoVerif
end CGSource21

-- CGFrameMoments
section CGSource22

open Set MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace ENNReal NNReal

namespace CondGeoVerif

private noncomputable def cgRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    StrongDual ℝ (Vec n) :=
  innerSL ℝ (WithLp.toLp 2 (M i))

private theorem cgRow_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (x : Vec n) : cgRow M i x = matVec M x i := by
  rw [cgRow, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [matVec, Matrix.mulVec, dotProduct, mul_comm]

private theorem cgRow_integrable {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Integrable (fun x : Vec n => (matVec M x i)^2) (gauss n) := by
  simp_rw [← cgRow_apply]
  have h : MemLp (cgRow M i) 2 (gauss n) :=
    (IsGaussian.memLp_two_id (μ := gauss n)).continuousLinearMap_comp (cgRow M i)
  exact h.integrable_sq

private theorem cgRow_square {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (∫ x, (matVec M x i)^2 ∂(gauss n)) = ∑ j, M i j ^ 2 := by
  simp_rw [← cgRow_apply]
  have h := variance_dual_stdGaussian (cgRow M i)
  rw [variance_eq_integral (cgRow M i).continuous.aemeasurable, integral_strongDual_stdGaussian] at h
  simpa only [sub_zero, cgRow, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq] using h

theorem cg_matVec_integrable_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun x => ‖matVec M x‖ ^ 2) (gauss n) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum _ (fun i _ => cgRow_integrable M i)

theorem cg_matVec_mean_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (∫ x, ‖matVec M x‖ ^ 2 ∂(gauss n)) = frob M ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => cgRow_integrable M i)]
  simp_rw [cgRow_square]
  rw [frob, Real.sq_sqrt (by positivity)]

theorem cg_frob_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frob Mᵀ = frob M := by
  unfold frob
  congr 1
  simpa [Matrix.transpose_apply] using
    (Finset.sum_comm (f := fun (i : Fin n) (j : Fin m) => M j i ^ 2))

theorem cg_matVec_sub {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) :
    matVec M x - matVec N x = matVec (M - N) x := by
  unfold matVec
  rw [Matrix.sub_mulVec]
  rfl

theorem cg_frame_tail {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ) {r : ℝ≥0}
    (hr : 0 < r) :
    gauss d {x | (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x)} ≤
      ENNReal.ofReal (frob (W - W') ^ 2 / (r : ℝ) ^ 2) := by
  let M := (W - W')ᵀ
  let g : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (‖matVec M x‖ ^ 2)
  have hg : Measurable g := by
    exact (ENNReal.continuous_ofReal.measurable.comp
      ((cg_matVec_continuous M).norm.pow 2).measurable)
  have hpos : 0 < (r : ℝ) ^ 2 := by positivity
  have ht : {x | (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x)} ⊆
      {x | ENNReal.ofReal ((r : ℝ)^2) ≤ g x} := by
    intro x hx
    change (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x) at hx
    rw [edist_dist, dist_eq_norm, cg_matVec_sub, ← Matrix.transpose_sub] at hx
    change (r : ℝ≥0∞) < ENNReal.ofReal ‖matVec M x‖ at hx
    have hh : (r : ℝ) < ‖matVec M x‖ := by
      by_contra! h
      have hh' := ENNReal.ofReal_le_ofReal h
      exact hx.not_ge (by simpa using hh')
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ r.2 hh.le 2)
  refine (measure_mono ht).trans ?_
  refine (meas_ge_le_lintegral_div hg.aemeasurable (by positivity) ENNReal.ofReal_ne_top).trans_eq ?_
  change ((∫⁻ x, ENNReal.ofReal (‖matVec M x‖ ^ 2) ∂(gauss d)) /
      ENNReal.ofReal ((r : ℝ) ^ 2)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (cg_matVec_integrable_norm_sq M)
        (Filter.Eventually.of_forall fun x => sq_nonneg ‖matVec M x‖),
      cg_matVec_mean_norm_sq, cg_frob_transpose, ENNReal.ofReal_div_of_pos hpos]

end CondGeoVerif

end CGSource22

-- CGVolumetricNet
section CGSource23

open MeasureTheory Set Metric
open scoped ENNReal

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A finite collection of r-separated centers in a bounded ball has a
dimension-proportional logarithmic size bound, by disjoint smaller balls. -/
theorem cg_card_separated_ball (s : Finset E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * r ≤ dist x y) :
    (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let d := Module.finrank ℝ E
  let c : ℝ≥0∞ := (volume : Measure E) (ball 0 1)
  have hc : 0 < c := measure_ball_pos volume _ (by norm_num)
  have hc' : c ≠ ∞ := measure_ball_ne_top
  have hb (x : E) {a : ℝ} (ha : 0 < a) :
      (volume : Measure E) (ball x a) = ENNReal.ofReal (a ^ d) * c :=
    Measure.addHaar_ball_of_pos volume x ha
  have hd : Set.PairwiseDisjoint (↑s : Set E) (fun x => ball x r) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    linarith [hsep x hx y hy hxy]
  have hsub : (⋃ x ∈ s, ball x r) ⊆ ball (0 : E) (R+r) := by
    intro y hy
    simp only [mem_iUnion, mem_ball] at hy ⊢
    obtain ⟨x, hx, hdist⟩ := hy
    have H := dist_triangle y x (0 : E)
    simp only [dist_zero_right] at H ⊢
    linarith [hs x hx, (show dist y (0 : E) = ‖y‖ from dist_zero_right y)]
  have heq : (volume : Measure E) (⋃ x ∈ s, ball x r) =
      (s.card : ℝ≥0∞) * (ENNReal.ofReal (r ^ d) * c) := by
    rw [measure_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)]
    simp_rw [hb _ hr]
    simp
  have hle := measure_mono (μ := (volume : Measure E)) hsub
  rw [heq, hb 0 (by linarith)] at hle
  have ht := ENNReal.toReal_mono (b := ENNReal.ofReal ((R+r)^d) * c)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc') hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ r^d by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ (R+r)^d by positivity)] at ht
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hc'
  have hu : (s.card : ℝ) * r^d ≤ (R+r)^d := by
    rw [← mul_assoc] at ht
    exact le_of_mul_le_mul_right ht hcR
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hr d)).mpr hu

/-- An internal finite net of a bounded set, with a volumetric size bound. -/
theorem cg_internal_net_of_bounded {A : Set E} {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hA : ∀ x ∈ A, ‖x‖ ≤ R) :
    ∃ s : Finset E, (↑s : Set E) ⊆ A ∧
      (∀ x ∈ A, ∃ y ∈ s, dist x y ≤ 2*r) ∧
      (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  classical
  let Ok (s : Finset E) : Prop := (↑s : Set E) ⊆ A ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*r ≤ dist x y
  let B : ℝ := ((R+r)/r) ^ Module.finrank ℝ E
  let P (n : ℕ) := ∃ s : Finset E, Ok s ∧ s.card = n
  have hsize {s : Finset E} (hs : Ok s) : (s.card : ℝ) ≤ B :=
    cg_card_separated_ball s hR hr (fun x hx => hA x (hs.1 hx)) hs.2
  have hsizeNat {s : Finset E} (hs : Ok s) : s.card ≤ ⌈B⌉₊ := by
    exact_mod_cast (hsize hs).trans (Nat.le_ceil B)
  have hzero : P 0 := ⟨∅, by simp [Ok], by simp⟩
  let N := Nat.findGreatest P ⌈B⌉₊
  obtain ⟨s, hs, hcard⟩ : P N := Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨s, hs.1, ?_, hsize hs⟩
  intro x hx
  by_contra! h
  have hxs : x ∉ s := fun H => (by linarith [h x H, dist_self x] : False)
  let t := insert x s
  have ht : Ok t := by
    refine ⟨?_, ?_⟩
    · intro z hz
      have hh : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      exact hh.elim (fun h => h ▸ hx) (fun hn => hs.1 hn)
    · intro y hy z hz hyz
      have hay : y = x ∨ y ∈ s := Finset.mem_insert.mp hy
      have haz : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      rcases hay with hyx | hys
      · rcases haz with hzx | hzs
        · exact (hyz (hyx.trans hzx.symm)).elim
        · rw [hyx]; exact (h z hzs).le
      · rcases haz with hzx | hzs
        · rw [hzx, dist_comm]; exact (h y hys).le
        · exact hs.2 y hys z hzs hyz
  have htc : t.card = N + 1 := by rw [show t = insert x s from rfl, Finset.card_insert_of_notMem hxs, hcard]
  have hmax := Nat.le_findGreatest (hsizeNat ht) (show P t.card from ⟨t, ht, rfl⟩)
  change t.card ≤ N at hmax
  omega

end

end CGSource23

-- CGFrameNet
section CGSource24

open Set Metric ProjLikeRetr.Stiefel
open scoped Matrix

namespace CondGeoVerif

private noncomputable def cgVecMat {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin d × Fin k) :=
  WithLp.toLp 2 (fun p => W p.1 p.2)

private theorem cg_vecMat_norm {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    ‖cgVecMat W‖ = frob W := by
  rw [EuclideanSpace.norm_eq, frob]
  congr 1
  simpa only [cgVecMat, Finset.univ_product_univ, Finset.sum_product,
    Real.norm_eq_abs, sq_abs] using
    (Finset.sum_product (s := (Finset.univ : Finset (Fin d))) (t := (Finset.univ : Finset (Fin k)))
      (f := fun p : Fin d × Fin k => W p.1 p.2 ^ 2))

private theorem cg_vecMat_dist {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ) :
    dist (cgVecMat W) (cgVecMat W') = frob (W-W') := by
  rw [dist_eq_norm, ← cg_vecMat_norm]
  rfl

theorem cg_stiefel_frob {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) : frob W = Real.sqrt k := by
  have hh : Wᵀ * W = 1 := hW
  have hcol (j : Fin k) : ∑ i : Fin d, W i j ^ 2 = 1 := by
    have H := congrFun (congrFun hh j) j
    simp [Matrix.mul_apply, Matrix.transpose_apply, pow_two] at H ⊢
    exact H
  unfold frob
  congr 1
  rw [Finset.sum_comm]
  simp [hcol]

/-- At fixed feature count, the logarithm of the number of frame candidates
grows at most linearly with ambient dimension. -/
theorem cg_stiefel_finite_net (d k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Net : Finset (Matrix (Fin d) (Fin k) ℝ), (↑Net : Set _) ⊆ stiefel d k ∧
      (∀ W ∈ stiefel d k, ∃ V ∈ Net, frob (W-V) ≤ ρ) ∧
      (Net.card : ℝ) ≤ ((Real.sqrt k + ρ/2)/(ρ/2)) ^ (d*k) := by
  classical
  let A := cgVecMat '' stiefel d k
  have hA (z : EuclideanSpace ℝ (Fin d × Fin k)) (hz : z ∈ A) :
      ‖z‖ ≤ Real.sqrt k := by
    rcases hz with ⟨W, hW, rfl⟩
    rw [cg_vecMat_norm, cg_stiefel_frob hW]
  obtain ⟨S, hS, hnet, hc⟩ := cg_internal_net_of_bounded
    (A := A) (Real.sqrt_nonneg k) (show 0 < ρ/2 by linarith) hA
  let decode (z : EuclideanSpace ℝ (Fin d × Fin k)) : Matrix (Fin d) (Fin k) ℝ :=
    fun i j => z (i,j)
  have he (z : EuclideanSpace ℝ (Fin d × Fin k)) : cgVecMat (decode z) = z := by
    ext p; rfl
  have hd (W : Matrix (Fin d) (Fin k) ℝ) : decode (cgVecMat W) = W := by
    ext i j; rfl
  refine ⟨S.image decode, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨W, hW, rfl⟩ := hS hz
    simpa [hd] using hW
  · intro W hW
    obtain ⟨z, hz, hzdist⟩ := hnet (cgVecMat W) ⟨W,hW,rfl⟩
    refine ⟨decode z, Finset.mem_image.mpr ⟨z,hz,rfl⟩, ?_⟩
    rw [← cg_vecMat_dist, he]
    linarith
  · have hcard := (show ((S.image decode).card : ℝ) ≤ (S.card : ℝ) by exact_mod_cast Finset.card_image_le)
    refine hcard.trans ?_
    simpa [finrank_euclideanSpace] using hc

end CondGeoVerif

end CGSource24

-- CGHaarGaussian
section CGSource25

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace CondGeoVerif

theorem cg_gauss_norm_sq_integrable (D : ℕ) :
    Integrable (fun z : Vec D => ‖z‖ ^ 2) (gauss D) := by
  simpa [matVec] using cg_matVec_integrable_norm_sq (1 : Matrix (Fin D) (Fin D) ℝ)

theorem cg_gauss_norm_sq_mean (D : ℕ) :
    (∫ z : Vec D, ‖z‖ ^ 2 ∂(gauss D)) = D := by
  have H := cg_matVec_mean_norm_sq (1 : Matrix (Fin D) (Fin D) ℝ)
  have hc : (1 : Matrix (Fin D) (Fin D) ℝ) ∈ ProjLikeRetr.Stiefel.stiefel D D := by
    change (1 : Matrix (Fin D) (Fin D) ℝ)ᵀ * 1 = 1
    simp
  simpa [matVec,cg_stiefel_frob hc,Real.sq_sqrt] using H

theorem cg_unit_inner_gaussian {D : ℕ} (u : Vec D) (hu : ‖u‖ = 1) :
    (gauss D).map (fun z => ⟪u,z⟫) = gaussianReal 0 1 := by
  let L : StrongDual ℝ (Vec D) := innerSL ℝ u
  change (stdGaussian (Vec D)).map L = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  dsimp [L]
  simp [innerSL_apply_norm,hu]

/-- Jensen for the positive exponential in lower-integral form, even when the
right-hand side is infinite. -/
theorem cg_exp_jensen_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    ENNReal.ofReal (Real.exp (∫ x, f x ∂μ)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
  let G (x : X) := Real.exp (f x)
  by_cases hh : (∫⁻ x, ENNReal.ofReal (G x) ∂μ) = ⊤
  · rw [show (fun x => ENNReal.ofReal (Real.exp (f x))) =
      (fun x => ENNReal.ofReal (G x)) from rfl,hh]
    exact le_top
  · have hm : Measurable G := Real.continuous_exp.measurable.comp hf
    have hG : Integrable G μ := ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm G).mpr (by
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, G] at *
      exact lt_top_iff_ne_top.mpr hh)⟩
    have H := convexOn_exp.map_integral_le (μ := μ) Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun x => mem_univ (f x)) hi hG
    change ENNReal.ofReal (Real.exp (∫ x, f x ∂μ)) ≤ ∫⁻ x, ENNReal.ofReal (G x) ∂μ
    rw [← ofReal_integral_eq_lintegral_ofReal hG (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal H

set_option maxHeartbeats 800000 in
theorem cg_gaussian_exp_square {a : ℝ} (ha : a < 1/2) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a*x^2)) ∂(gaussianReal 0 1)) =
      ENNReal.ofReal ((1-2*a)^ (-(1/2 : ℝ))) := by
  let b := 1/2-a
  have hb : 0 < b := sub_pos.mpr ha
  have hc : 0 < 1-2*a := by linarith
  let C := (Real.sqrt (2*Real.pi))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcalc (x : ℝ) :
      gaussianPDFReal 0 1 x * Real.exp (a*x^2) = C * Real.exp (-b*x^2) := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero, C]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [b]
    ring
  rw [gaussianReal_of_var_ne_zero _ (by norm_num),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  simp only [Pi.mul_apply, gaussianPDF]
  simp_rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),hcalc]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hb).const_mul C)
        (Filter.Eventually.of_forall fun x => mul_nonneg hC (Real.exp_pos _).le),
      integral_const_mul, integral_gaussian]
  congr 1
  dsimp [C]
  rw [mul_comm, ← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
  have he : (Real.pi / b) / (2 * Real.pi) = (1-2*a)⁻¹ := by
    field_simp [Real.pi_pos.ne',hb.ne',hc.ne']
    dsimp [b]
    ring
  rw [he, Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg hc.le]

end CondGeoVerif

end CGSource25

-- CGHaarRotation
section CGSource26

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace CondGeoVerif

theorem cg_unit_rotation {D : ℕ} (u v : Vec D) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ∃ R : Vec D ≃ₗᵢ[ℝ] Vec D, R u = v := by
  by_cases hn : u+v = 0
  · exact ⟨LinearIsometryEquiv.neg ℝ, (neg_eq_of_add_eq_zero_right hn)⟩
  let R := (ℝ ∙ (u+v)).reflection
  have hh : 2 * ⟪u+v,u⟫ = ‖u+v‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,real_inner_comm v u]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu,hv]
    ring
  have hn' : 0 < ‖u+v‖^2 := pow_pos (norm_pos_iff.mpr hn) 2
  have hs : 2 * (⟪u+v,u⟫ / ‖u+v‖^2) = 1 := by
    rw [← mul_div_assoc,hh,div_self hn'.ne']
  refine ⟨R,?_⟩
  dsimp only [R]
  rw [Submodule.reflection_singleton_apply]
  have hTwo (x : Vec D) : (2:ℕ) • x = (2:ℝ) • x := by simp [two_nsmul,two_smul]
  rw [hTwo, smul_smul, RCLike.ofReal_real_eq_id, id_eq, hs, one_smul]
  abel

theorem cg_matrix_rotation {D : ℕ} (R : Vec D ≃ₗᵢ[ℝ] Vec D) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin D) ℝ, ∀ z, matVec O z = R z := by
  let O : Matrix (Fin D) (Fin D) ℝ := Matrix.toEuclideanLin.symm R.toLinearEquiv.toLinearMap
  have hL : O.toEuclideanLin = R.toLinearEquiv.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hm (x : Vec D) : matVec O x = R x := by
    calc
      _ = O.toEuclideanLin x := (Matrix.toEuclideanLin_apply O x).symm
      _ = _ := by rw [hL]; rfl
  refine ⟨O,?_,hm⟩
  rw [Matrix.mem_orthogonalGroup_iff']
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro z
  change matVec (Oᵀ*O) z = matVec (1 : Matrix (Fin D) (Fin D) ℝ) z
  rw [← cg_matVec_mul]
  have h1 : matVec (1 : Matrix (Fin D) (Fin D) ℝ) z = z := by simp [matVec]
  rw [h1]
  apply ext_inner_left ℝ
  intro x
  rw [← cg_matVec_adjoint O x (matVec O z), hm,hm,R.inner_map_map]

noncomputable def cgFrameColumn {D k : ℕ} (V : Matrix (Fin D) (Fin k) ℝ) (j : Fin k) : Vec D :=
  WithLp.toLp 2 (fun i => V i j)

theorem cg_frameColumn_measurable {D k : ℕ} (j : Fin k) :
    Measurable (fun V : Matrix (Fin D) (Fin k) ℝ => cgFrameColumn V j) := by
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr (fun i => (measurable_pi_apply j).comp (measurable_pi_apply i)))

theorem cg_frameColumn_norm {D k : ℕ} {V : Matrix (Fin D) (Fin k) ℝ}
    (hV : V ∈ stiefel D k) (j : Fin k) : ‖cgFrameColumn V j‖ = 1 := by
  have H : Vᵀ*V = 1 := hV
  have H' := congrFun (congrFun H j) j
  have hs : ‖cgFrameColumn V j‖^2 = (1:ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [cgFrameColumn,Matrix.mul_apply,pow_two] using H'
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hs

theorem cg_frameColumn_invariant {D k : ℕ} (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw ν) (j : Fin k) (R : Vec D ≃ₗᵢ[ℝ] Vec D) :
    (ν.map (fun W => cgFrameColumn W j)).map R = ν.map (fun W => cgFrameColumn W j) := by
  obtain ⟨O,hO,hEq⟩ := cg_matrix_rotation R
  let L (W : Matrix (Fin D) (Fin k) ℝ) := O*W
  have hL : Measurable L := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro l
    change Measurable (fun W : Matrix (Fin D) (Fin k) ℝ => ∑ p, O i p * W p l)
    exact Finset.measurable_sum _ fun p _ =>
      measurable_const.mul ((measurable_pi_apply l : Measurable (fun y : Fin k → ℝ => y l)).comp
        (measurable_pi_apply p : Measurable (fun W : Fin D → Fin k → ℝ => W p)))
  rw [Measure.map_map R.continuous.measurable (cg_frameColumn_measurable j)]
  have he : (R ∘ (fun W => cgFrameColumn W j)) = (fun W => cgFrameColumn W j) ∘ L := by
    funext W
    change R (cgFrameColumn W j) = cgFrameColumn (O*W) j
    rw [← hEq]
    rfl
  rw [he, ← Measure.map_map (cg_frameColumn_measurable j) hL, hν.2 O hO]

end CondGeoVerif

end CGSource26

-- CGHaarScalarExp
section CGSource27

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix
set_option maxHeartbeats 900000

namespace CondGeoVerif

theorem cg_radial_exp {D : ℕ} (ν : Measure (Vec D))
    (hν : ∀ R : Vec D ≃ₗᵢ[ℝ] Vec D, ν.map R = ν)
    (u : Vec D) (hu : ‖u‖ = 1) (a : ℝ) (z : Vec D) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖z‖^2 * ⟪u,x⟫^2)) ∂ν) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * ⟪z,x⟫^2)) ∂ν := by
  by_cases hz : z = 0
  · simp [hz]
  let v := ‖z‖⁻¹ • z
  have hn : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz).ne'
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  obtain ⟨R,hR⟩ := cg_unit_rotation u v hu hv
  have hscale : z = ‖z‖ • R u := by
    rw [hR]
    dsimp [v]
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
  let T (x : Vec D) := ENNReal.ofReal (Real.exp (a * ⟪z,x⟫^2))
  have hT : Measurable T := by dsimp [T]; fun_prop
  have he (x : Vec D) : ENNReal.ofReal (Real.exp (a*‖z‖^2*⟪u,x⟫^2)) = T (R x) := by
    dsimp [T]
    have hi : ⟪z,R x⟫ = ‖z‖ * ⟪u,x⟫ := by
      conv_lhs => rw [hscale,real_inner_smul_left,R.inner_map_map]
    rw [hi]
    congr 2
    ring
  simp_rw [he]
  change (∫⁻ x, T (R x) ∂ν) = ∫⁻ x, T x ∂ν
  rw [← lintegral_map hT R.continuous.measurable,hν]

/-- On a rotationally invariant unit sphere, a squared linear projection has
a Gaussian upper bound on its positive exponential moment. -/
theorem cg_spherical_exp {D : ℕ} (hD : 0 < D) (ν : Measure (Vec D))
    [IsProbabilityMeasure ν] (hν : ∀ R : Vec D ≃ₗᵢ[ℝ] Vec D, ν.map R = ν)
    (hSphere : ∀ᵐ x ∂ν, ‖x‖ = 1) (u : Vec D) (hu : ‖u‖ = 1)
    (t : ℝ) (ht : t < (D : ℝ)/2) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t * ⟪u,x⟫^2)) ∂ν) ≤
      ENNReal.ofReal ((1 - 2*t/(D : ℝ)) ^ (-(1/2:ℝ))) := by
  let a := t/(D : ℝ)
  let μ := gauss D
  let f (x z : Vec D) := ENNReal.ofReal (Real.exp (a*‖z‖^2*⟪u,x⟫^2))
  let g (z x : Vec D) := ENNReal.ofReal (Real.exp (a*⟪z,x⟫^2))
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have ha : a < 1/2 := (div_lt_iff₀ hD').mpr (by linarith)
  have he (x : Vec D) : ENNReal.ofReal (Real.exp (t*⟪u,x⟫^2)) ≤ ∫⁻ z, f x z ∂μ := by
    let j (z : Vec D) := (a*⟪u,x⟫^2) * ‖z‖^2
    have hm : Measurable j := by dsimp [j]; fun_prop
    have hi : Integrable j μ := (cg_gauss_norm_sq_integrable D).const_mul _
    have hj : (∫ z, j z ∂μ) = t*⟪u,x⟫^2 := by
      unfold j μ
      rw [integral_const_mul, cg_gauss_norm_sq_mean]
      dsimp [a]
      field_simp
    have H := cg_exp_jensen_lintegral hm hi
    rw [hj] at H
    exact H.trans_eq (lintegral_congr (fun z => by dsimp [j,f]; congr 2; ring))
  have hf : Measurable (Function.uncurry f) := by dsimp [f, Function.uncurry]; fun_prop
  have hg : Measurable (Function.uncurry g) := by dsimp [g, Function.uncurry]; fun_prop
  calc
    _ ≤ ∫⁻ x, ∫⁻ z, f x z ∂μ ∂ν := lintegral_mono he
    _ = ∫⁻ z, ∫⁻ x, f x z ∂ν ∂μ := lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ z, ∫⁻ x, g z x ∂ν ∂μ := lintegral_congr (fun z => cg_radial_exp ν hν u hu a z)
    _ = ∫⁻ x, ∫⁻ z, g z x ∂μ ∂ν := lintegral_lintegral_swap hg.aemeasurable
    _ = ∫⁻ _ : Vec D, ENNReal.ofReal ((1-2*a)^ (-(1/2:ℝ))) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hSphere] with x hx
      have hh : Measurable (fun z : Vec D => ⟪x,z⟫) := by fun_prop
      have hF : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (a*z^2))) := by fun_prop
      dsimp only [g,μ]
      simp_rw [real_inner_comm x]
      rw [← lintegral_map hF hh, cg_unit_inner_gaussian x hx, cg_gaussian_exp_square ha]
    _ = _ := by
      simp only [lintegral_const, measure_univ, mul_one]
      congr 2
      dsimp [a]
      ring

end CondGeoVerif

end CGSource27

-- CGHaarAverage
section CGSource28

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
set_option maxHeartbeats 850000

namespace CondGeoVerif

theorem cg_frame_entry_inner {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ) (i j : Fin k) :
    (Vᵀ*W) i j = ⟪cgFrameColumn V i,cgFrameColumn W j⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [cgFrameColumn,Matrix.mul_apply,dotProduct,mul_comm]

theorem cg_frameColumn_sphere {D k : ℕ} (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw ν) (j : Fin k) :
    ∀ᵐ x ∂(ν.map (fun W => cgFrameColumn W j)), ‖x‖ = 1 := by
  apply ae_iff.mpr
  have hS : MeasurableSet {a : Vec D | ¬‖a‖ = 1} :=
    (measurableSet_eq_fun continuous_norm.measurable measurable_const).compl
  rw [Measure.map_apply (cg_frameColumn_measurable j) hS]
  refine measure_mono_null ?_ hν.1
  intro W hW hw
  exact hW (cg_frameColumn_norm hw j)

theorem cg_stiefel_entry_exp {D k : ℕ} (hD : 0 < D)
    (ν : Measure (Matrix (Fin D) (Fin k) ℝ)) [IsProbabilityMeasure ν]
    (hν : IsRotInvStiefelLaw ν) (i j : Fin k) (t : ℝ) (ht : t < (D : ℝ)/2) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (t*((p.1ᵀ*p.2) i j)^2)) ∂(ν.prod ν)) ≤
      ENNReal.ofReal ((1 - 2*t/(D:ℝ))^(-(1/2:ℝ))) := by
  let M := ν.map (fun W => cgFrameColumn W j)
  letI : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map (cg_frameColumn_measurable j).aemeasurable
  let B : ℝ≥0∞ := ENNReal.ofReal ((1-2*t/(D:ℝ))^(-(1/2:ℝ)))
  let f (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    ENNReal.ofReal (Real.exp (t*⟪cgFrameColumn p.1 i,cgFrameColumn p.2 j⟫^2))
  have hmI : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
      ⟪cgFrameColumn p.1 i,cgFrameColumn p.2 j⟫) :=
    continuous_inner.measurable.comp (((cg_frameColumn_measurable i).comp measurable_fst).prodMk
      ((cg_frameColumn_measurable j).comp measurable_snd))
  have hm : Measurable f :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hmI.pow_const 2)))
  have htS : ∀ᵐ V ∂ν, V ∈ stiefel D k := ae_iff.mpr hν.1
  have H (V : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) :
      (∫⁻ W, f (V,W) ∂ν) ≤ B := by
    let u := cgFrameColumn V i
    have hu : ‖u‖=1 := cg_frameColumn_norm hV i
    have hm' : Measurable (fun x : Vec D => ENNReal.ofReal (Real.exp (t*⟪u,x⟫^2))) := by fun_prop
    have H := cg_spherical_exp hD M (cg_frameColumn_invariant ν hν j)
      (cg_frameColumn_sphere ν hν j) u hu t ht
    rw [← lintegral_map hm' (cg_frameColumn_measurable j)]
    exact H
  simp_rw [cg_frame_entry_inner]
  change ∫⁻ p, f p ∂(ν.prod ν) ≤ B
  rw [lintegral_prod _ hm.aemeasurable]
  have hbound : ∀ᵐ V ∂ν, (∫⁻ W, f (V,W) ∂ν) ≤ (fun _ => B) V :=
    htS.mono (fun V hV => H V hV)
  exact (lintegral_mono_ae hbound).trans_eq (by simp)

theorem cg_finite_exp_sum_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (X : I → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    {N : ℝ} (hN : 0 < N) (hc : (Fintype.card I : ℝ) = N) {B : ℝ≥0∞}
    (hE : ∀ i, (∫⁻ x, ENNReal.ofReal (Real.exp (N * X i x)) ∂μ) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, X i x)) ∂μ) ≤ B := by
  let c := 1/N
  have hcp : 0 ≤ c := by dsimp [c]; positivity
  have hcN : c*N=1 := by dsimp[c]; field_simp
  have hweight : (∑ _ : I, c) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,mul_comm,hcN]
  have hpoint (x : Ω) : Real.exp (∑ i, X i x) ≤ ∑ i, c * Real.exp (N*X i x) := by
    have H := convexOn_exp.map_sum_le (t := (Finset.univ : Finset I))
      (w := fun _ => c) (p := fun i => N * X i x) (fun _ _ => hcp) hweight (fun _ _ => mem_univ _)
    simp only [smul_eq_mul] at H
    simpa only [← mul_assoc,hcN,one_mul] using H
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (∑ i, c * Real.exp (N*X i x)) ∂μ :=
      lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hpoint x))
    _ = ∑ i, ENNReal.ofReal c * (∫⁻ x, ENNReal.ofReal (Real.exp (N * X i x)) ∂μ) := by
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hcp (Real.exp_pos _).le),
        ENNReal.ofReal_mul hcp]
      have hm (i : I) : Measurable (fun x => ENNReal.ofReal (Real.exp (N * X i x))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hX i)))
      have hm' (i : I) : Measurable (fun x => ENNReal.ofReal c * ENNReal.ofReal (Real.exp (N * X i x))) :=
        measurable_const.mul (hm i)
      rw [lintegral_finsetSum (Finset.univ : Finset I) (fun i _ => hm' i)]
      exact Finset.sum_congr rfl (fun i _ => lintegral_const_mul _ (hm i))
    _ ≤ ∑ _ : I, ENNReal.ofReal c * B :=
      Finset.sum_le_sum (fun i _ => by gcongr; exact hE i)
    _ = B := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),hc,mul_comm N c,hcN,ENNReal.ofReal_one,one_mul]

end CondGeoVerif

end CGSource28

-- CGExactHaar
section CGSource29

open MeasureTheory
open scoped ENNReal Matrix RealInnerProductSpace

namespace CondGeoVerif

/-- **Lemma B.4 (Haar-frame overlap moments)** (Chen, *The Conditional Geometry of Statistical
Verification*, manuscript, October 2026, sha256 07a66d18…, §B.4, p.26 = PDF p.29). Let `V, W` be
independent uniform elements of the Stiefel manifold of orthonormal `k`-frames in `ℝᴰ`. For
`0 ≤ t < D/(2k²)`, `E exp{t‖VᵀW‖_F²} ≤ (1 − 2tk²/D)^{−1/2}`. The proof is valid for `k = 1`.

**Formalization Note** The uniform law is any rotation-invariant probability measure carried by
the Stiefel set (`IsRotInvStiefelLaw`), which is the Haar law; independence is the product
`ν ⊗ ν`. The expectation is a lower Lebesgue integral of the nonnegative integrand, so no
integrability is presupposed. -/
theorem lemma_B_4 {D k : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D)
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ)))
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t < D / (2 * k ^ 2)) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (t * frob (p.1ᵀ * p.2) ^ 2))
        ∂((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ)))
      ≤ ENNReal.ofReal ((1 - 2 * t * k ^ 2 / D) ^ (-(1 / 2 : ℝ))) := by
  let Q : Measure (Matrix (Fin D) (Fin k) ℝ) := ν
  let L : Measure (Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) := Q.prod Q
  let N := (k:ℝ)^2
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by omega
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have ht' : t*N < D/2 := by
    have H := (lt_div_iff₀ (show 0 < 2*(k:ℝ)^2 by positivity)).mp ht
    dsimp [N]
    linarith
  let B : ℝ≥0∞ := ENNReal.ofReal ((1 - 2*t*N/(D:ℝ))^(-(1/2:ℝ)))
  let x (i : Fin k × Fin k) (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    t * ((p.1ᵀ*p.2) i.1 i.2)^2
  have hxm (i : Fin k × Fin k) : Measurable (x i) := by
    dsimp [x]
    simp_rw [cg_frame_entry_inner]
    have hm (j : Fin k) : Measurable (fun V : Matrix (Fin D) (Fin k) ℝ => cgFrameColumn V j) :=
      cg_frameColumn_measurable j
    have h : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
        cgFrameColumn p.1 i.1) := (hm i.1).comp measurable_fst
    have h' : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
        cgFrameColumn p.2 i.2) := (hm i.2).comp measurable_snd
    exact measurable_const.mul ((continuous_inner.measurable.comp (h.prodMk h')).pow_const _)
  have hpt (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :
      t * frob (p.1ᵀ*p.2)^2 = ∑ i : Fin k × Fin k, x i p := by
    unfold frob
    rw [Real.sq_sqrt (by positivity)]
    simp [x, ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
  have hE (i : Fin k × Fin k) :
      (∫⁻ p, ENNReal.ofReal (Real.exp (N * x i p)) ∂L) ≤ B := by
    have H := cg_stiefel_entry_exp hD Q hν i.1 i.2 (t*N) ht'
    unfold L
    change (∫⁻ p, ENNReal.ofReal (Real.exp (N * (t*((p.1ᵀ*p.2) i.1 i.2)^2))) ∂(Q.prod Q)) ≤ B
    simpa [B, mul_assoc, mul_comm N t, mul_left_comm] using H
  have hc : (Fintype.card (Fin k × Fin k) : ℝ) = N := by simp [N,pow_two]
  have h := cg_finite_exp_sum_bound L x hxm hN hc hE
  change (∫⁻ p, ENNReal.ofReal (Real.exp (t * frob (p.1ᵀ*p.2)^2)) ∂L) ≤ _
  simp_rw [hpt]
  simpa [B,N,mul_assoc] using h

end CondGeoVerif


end CGSource29

-- CGChaosLink
section CGSource30

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix

namespace CondGeoVerif

/-- Only the linear and quadratic gap degrees are needed by the likelihood kernel. -/
def cgLowChaosEstimate : Prop :=
  ∀ {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ), IsContraction R →
    ∀ j : Fin 2, ∀ b : Vec k → ℝ, MemLp b 2 (gauss k) →
      (∀ q : MvPolynomial (Fin k) ℝ, q.totalDegree < (j : ℕ)+1 →
        ∫ z, b z * MvPolynomial.eval (fun i => z i) q ∂(gauss k) = 0) →
      |∫ p, b p.1 * b p.2 ∂(corrPair R)| ≤
        opNorm R ^ ((j : ℕ)+1) * (∫ z, b z^2 ∂(gauss k))

theorem cg_opNorm_nonneg {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ opNorm R := by
  let L : Vec k →L[ℝ] Vec k := R.toEuclideanLin.toContinuousLinearMap
  have H (x : Vec k) : L x = matVec R x := Matrix.toEuclideanLin_apply R x
  let I := {v : Vec k // ‖v‖ ≤ 1}
  have hb : BddAbove (Set.range fun v : I => ‖matVec R v.val‖) := by
    refine ⟨‖L‖, ?_⟩
    rintro _ ⟨v,rfl⟩
    change ‖matVec R v.val‖ ≤ ‖L‖
    rw [← H]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) v.2)
  let v : I := ⟨0, by simp⟩
  exact (norm_nonneg (matVec R v.val)).trans (le_ciSup hb v)

theorem cg_hidden_section_integrable {k D : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (j : Fin 2) {e : Vec k → Vec k → ℝ} (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2))
    (heE : ∀ u, e u ∈ errorAllocs j η k) (V W : Matrix (Fin D) (Fin k) ℝ) :
    Integrable (fun u => ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z)
      ∂(gauss D)) (gauss k) := by
  let G (p : Vec k × Vec D) :=
    normAlloc η e p.1 (matVec Vᵀ p.2) * normAlloc η e p.1 (matVec Wᵀ p.2)
  have hG : Measurable G :=
    ((cg_normalized_alloc_measurable he).comp (measurable_fst.prodMk
      ((cg_matVec_continuous Vᵀ).measurable.comp measurable_snd))).mul
      ((cg_normalized_alloc_measurable he).comp (measurable_fst.prodMk
        ((cg_matVec_continuous Wᵀ).measurable.comp measurable_snd)))
  let C := 1 / Real.sqrt (η*(1-η))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hGi : Integrable G ((gauss k).prod (gauss D)) := by
    apply Integrable.of_bound hG.aestronglyMeasurable (C*C)
    filter_upwards [] with p
    change |normAlloc η e p.1 (matVec Vᵀ p.2) * normAlloc η e p.1 (matVec Wᵀ p.2)| ≤ _
    rw [abs_mul]
    exact mul_le_mul (cg_normalized_abs_bound hη0 hη1 j (heE p.1) _)
      (cg_normalized_abs_bound hη0 hη1 j (heE p.1) _) (abs_nonneg _) hC
  exact hGi.integral_prod_left

theorem cg_hidden_section_corr {k D : ℕ} {η : ℝ} {e : Vec k → Vec k → ℝ}
    (j : Fin 2) (u : Vec k) (he : e u ∈ errorAllocs j η k)
    (V W : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k) :
    (∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z) ∂(gauss D)) =
      ∫ p, normAlloc η e u p.1 * normAlloc η e u p.2 ∂(corrPair (Vᵀ * W)) := by
  have hvm : Measurable (fun z => (matVec Vᵀ z,matVec Wᵀ z)) :=
    (cg_matVec_continuous Vᵀ).measurable.prodMk (cg_matVec_continuous Wᵀ).measurable
  have hB : Measurable (normAlloc η e u) := (he.1.sub_const _).div_const _
  have hM : Measurable (fun p : Vec k × Vec k => normAlloc η e u p.1 * normAlloc η e u p.2) :=
    (hB.comp measurable_fst).mul (hB.comp measurable_snd)
  rw [← integral_map hvm.aemeasurable hM.aestronglyMeasurable, cg_frame_pair_map V W hV hW]

theorem cg_kernel_contraction_of_lowChaos (hChaos : cgLowChaosEstimate)
    {k D : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (V W : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k) :
    |∫ u, ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z)
      ∂(gauss D) ∂(gauss k)| ≤ opNorm (Vᵀ*W)^((j : ℕ)+1) := by
  let R := Vᵀ * W
  let B := opNorm R ^ ((j : ℕ)+1)
  have hR : IsContraction R := cg_frame_cross_contraction V W hV hW
  have hB : 0 ≤ B := pow_nonneg (cg_opNorm_nonneg R) _
  let M (u : Vec k) := ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z) ∂(gauss D)
  have hMi : Integrable M (gauss k) := cg_hidden_section_integrable hη0 hη1 j he heE V W
  have hpt (u : Vec k) : |M u| ≤ B := by
    unfold M
    rw [cg_hidden_section_corr j u (heE u) V W hV hW]
    have H := hChaos R hR j _ (cg_normalized_memLp_two hη0 hη1 j (heE u))
      (cg_normalized_low_orthogonality hη0 hη1 j (heE u))
    exact H.trans ((mul_le_mul_of_nonneg_left (cg_normalized_alloc_second_le_one hη0 hη1 j (heE u))
      hB).trans_eq (mul_one B))
  change |∫ u, M u ∂(gauss k)| ≤ B
  have hh : ∀ᵐ u ∂(gauss k), ‖M u‖ ≤ B := Filter.Eventually.of_forall (fun u => by
    rw [Real.norm_eq_abs]; exact hpt u)
  have H := norm_integral_le_of_norm_le_const hh
  simpa [Real.norm_eq_abs] using H

end CondGeoVerif

end CGSource30

-- CGOverlapBounds
section CGSource31

open MeasureTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_opNorm_le_frob {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) :
    opNorm R ≤ frob R := by
  unfold opNorm
  letI : Nonempty {v : Vec n // ‖v‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  apply ciSup_le
  intro ⟨v,hv⟩
  have hv2 : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hvs : (∑ j, v j^2) ≤ 1 := by
    simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using hv2
  have hsum : ∑ i, (matVec R v i)^2 ≤ ∑ i, ∑ j, R i j^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    change (∑ j, R i j * v j)^2 ≤ _
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_of_le_one_right (by positivity) hvs)
  have hm : ‖matVec R v‖^2 ≤ ∑ i, ∑ j, R i j^2 := by
    simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using hsum
  exact Real.le_sqrt_of_sq_le hm

theorem cg_exp_small (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  apply (le_div_iff₀ (by linarith)).mpr
  have h := mul_le_mul_of_nonneg_left ((show 1-x ≤ Real.exp (-x) by linarith [Real.add_one_le_exp (-x)])) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  exact h

theorem cg_haar_rpow_small (a : ℝ) (ha : a ≤ 1/50) :
    (1-a) ^ (-(1/2 : ℝ)) ≤ 50/49 := by
  have h : 0 < 1-a := by linarith
  rw [Real.rpow_neg h.le, ← Real.sqrt_eq_rpow]
  have hs : (49/50 : ℝ) ≤ Real.sqrt (1-a) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  rw [inv_eq_one_div]
  calc
    _ ≤ 1 / (49/50 : ℝ) := one_div_le_one_div_of_le (by norm_num) hs
    _ = _ := by norm_num

theorem cg_power_le_exp (K r : ℝ) (n : ℕ) (hK : 0 ≤ K) (hr : K ≤ 1+r) :
    K^n ≤ Real.exp (n*r) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hK (hr.trans (by linarith [Real.add_one_le_exp r])) n

theorem cg_linear_power_le_exp (K r : ℝ) (n : ℕ) (hK : 0 ≤ K) (hr : K ≤ 1+r) :
    K^n ≤ Real.exp (1/100 : ℝ) * Real.exp ((25*(n:ℝ)^2) * r^2) := by
  rw [← Real.exp_add]
  exact (cg_power_le_exp K r n hK hr).trans (Real.exp_le_exp.mpr (by
    nlinarith [sq_nonneg (5*(n:ℝ)*r-1/10)]))

set_option maxHeartbeats 850000 in
theorem cg_haar_overlap_power_bound {D k : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D)
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ)))
    (K : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ → ℝ)
    (j : Fin 2) (n : ℕ) (hn0 : j = 0 → (n : ℝ) ≤ Real.sqrt D / (100*k))
    (hn1 : j = 1 → (n : ℝ) ≤ D / (100*k^2))
    (hK : ∀ᵐ p ∂((ν : Measure _).prod (ν : Measure _)),
      0 ≤ K p ∧ |K p - 1| ≤ opNorm (p.1ᵀ * p.2)^((j:ℕ)+1))
    (hm : AEMeasurable K ((ν : Measure _).prod (ν : Measure _))) :
    (∫ p, (K p)^n ∂((ν : Measure _).prod (ν : Measure _))) < 10/9 := by
  let L : Measure (Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    (ν : Measure _).prod (ν : Measure _)
  let r (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) := frob (p.1ᵀ*p.2)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hD' : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hub (t : ℝ) (ht0 : 0 ≤ t) (ht : 2*t*(k:ℝ)^2/(D:ℝ) ≤ 1/50) :
      (∫⁻ p, ENNReal.ofReal (Real.exp (t*(r p)^2)) ∂L) ≤ ENNReal.ofReal (50/49) := by
    have H := (div_le_iff₀ hD').mp ht
    have ht' : t < (D:ℝ)/(2*(k:ℝ)^2) := (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    exact (lemma_B_4 hk hkD ν hν t ht0 ht').trans
      (ENNReal.ofReal_le_ofReal (cg_haar_rpow_small _ ht))
  have hkReal : ∀ᵐ p ∂L, 0 ≤ K p ∧ K p ≤ 1+(r p)^((j:ℕ)+1) := by
    filter_upwards [hK] with p hp
    have ho := pow_le_pow_left₀ (cg_opNorm_nonneg _) (cg_opNorm_le_frob (p.1ᵀ*p.2)) ((j:ℕ)+1)
    exact ⟨hp.1,by linarith [(le_abs_self (K p-1)).trans (hp.2.trans ho)]⟩
  have Hreal : (∫ p, K p ^ n ∂L) = (∫⁻ p, ENNReal.ofReal (K p ^ n) ∂L).toReal := by
    have hF : AEMeasurable (fun p => ENNReal.ofReal (K p ^ n)) L :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hm.pow_const n)
    exact (integral_congr_ae (hkReal.mono fun p hp =>
      (ENNReal.toReal_ofReal (pow_nonneg hp.1 n)).symm)).trans
        (integral_toReal hF (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)))
  change (∫ p, K p ^ n ∂L) < _
  rw [Hreal]
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with hj | hj
  · have H := (le_div_iff₀ (by positivity : 0 < 100*(k:ℝ))).mp (hn0 hj)
    have H' := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)*(100*k) by positivity) H 2
    rw [Real.sq_sqrt hD'.le] at H'
    let t : ℝ := 25*(n:ℝ)^2
    have HT : 2*t*(k:ℝ)^2/(D:ℝ) ≤ 1/50 := (div_le_iff₀ hD').mpr (by dsimp [t]; nlinarith)
    have hb := hub t (by dsimp [t]; positivity) HT
    have hb' : (∫⁻ p, ENNReal.ofReal (Real.exp (1/100 : ℝ) * Real.exp (t*(r p)^2)) ∂L)
        ≤ ENNReal.ofReal ((100/99)*(50/49)) := by
      simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 100/99)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by
        convert cg_exp_small (1/100) (by norm_num) using 1 <;> norm_num)) hb
    have hf := (lintegral_mono_ae (μ := L) (hkReal.mono (fun p hp =>
      ENNReal.ofReal_le_ofReal (cg_linear_power_le_exp (K p) (r p) n hp.1
        (by simpa [hj] using hp.2))))).trans hb'
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
    exact htr.trans_lt (by norm_num)
  · have H := (le_div_iff₀ (by positivity : 0 < 100*(k:ℝ)^2)).mp (hn1 hj)
    have HT : 2*(n:ℝ)*(k:ℝ)^2/(D:ℝ) ≤ 1/50 := (div_le_iff₀ hD').mpr (by nlinarith)
    have hb := hub n (by positivity) HT
    have hf := (lintegral_mono_ae (μ := L) (hkReal.mono (fun p hp =>
      ENNReal.ofReal_le_ofReal (cg_power_le_exp (K p) ((r p)^2) n hp.1
        (by simpa [hj] using hp.2))))).trans hb
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
    exact htr.trans_lt (by norm_num)

end CondGeoVerif

end CGSource31

-- CGExactKernelReduction
section CGSource32

open MeasureTheory ProjLikeRetr.Stiefel
open scoped Matrix ENNReal

namespace CondGeoVerif

/-- **The likelihood kernel bound (B.4), with the identities (B.3)** (Chen, *The Conditional
Geometry of Statistical Verification*, manuscript, October 2026, sha256 07a66d18…, §B.3, p.26 =
PDF p.29). Let `e` be a jointly measurable allocation with `e(u, ·) ∈ E_j` for every `u`, `Q` the
random-noise anchor and `P_V`, `P_W` the alternatives of two residual frames `V, W ∈ ℝ^{D×k}`.
With `r₀ = af(U)`, `a = 1 − 2η`, `r_V = f(U)(1 − 2e(U, VᵀZ))` and `∆_V = r_V − r₀`, the
one-observation likelihood cross-moment satisfies
`K(V, W) := E_Q[(dP_V/dQ)(dP_W/dQ)] = 1 + E∆_V(X)∆_W(X)/(1 − a²)
= 1 + E_U E_Z[b_U(VᵀZ)b_U(WᵀZ)]`, `b_u(g) = (e(u, g) − η)/√(η(1 − η))` (B.3), and with `s = j + 1`
and `R = VᵀW`, `|K(V, W) − 1| ≤ ‖VᵀW‖_op^{j+1}` (B.4). Also `K(V, W) ≥ 0`.

**Formalization Note** Labels are `Bool`; the paper's `±1` regressions are transcribed with
`sgn`. `E∆_V∆_W` is an expectation over `X ∼ N(0, I_d)`, `d = k + D`. The laws are given through
their characterizing property `IsLabelLaw`; densities are Radon–Nikodym derivatives. -/
theorem cg_eq_B_4_of_lowChaos (hChaos : cgLowChaosEstimate) {k D : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f : Vec k → Bool) (hf : Measurable f) (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (Q : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (V W : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k)
    (PV PW : ProbabilityMeasure (Vec (k + D) × Bool))
    (hPV : IsLabelLaw (PV : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (hPW : IsLabelLaw (PW : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e W)) :
    let a : ℝ := 1 - 2 * η
    let Δ : Matrix (Fin D) (Fin k) ℝ → Vec (k + D) → ℝ := fun V' x =>
      sgn (f (splitU x)) * (1 - 2 * hiddenErr e V' x) - a * sgn (f (splitU x))
    let K : ℝ := likKernel (Q : Measure (Vec (k + D) × Bool)) (PV : Measure (Vec (k + D) × Bool))
      (PW : Measure (Vec (k + D) × Bool))
    K = 1 + (∫ x, Δ V x * Δ W x ∂(gauss (k + D))) / (1 - a ^ 2) ∧
    K = 1 + ∫ u, ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z)
      ∂(gauss D) ∂(gauss k) ∧
    |K - 1| ≤ opNorm (Vᵀ * W) ^ ((j : ℕ) + 1) ∧
    0 ≤ K := by
  intro a Δ K
  obtain ⟨h1,h2,h0⟩ := cg_hidden_kernel_equalities hη0 (by linarith) f hf j e he heE Q PV PW hQ V W hPV hPW
  refine ⟨h1,h2,?_,h0⟩
  have H := cg_kernel_contraction_of_lowChaos hChaos hη0 (by linarith) j e he heE V W hV hW
  dsimp only [K]
  rw [h2]
  simpa only [add_sub_cancel_left] using H

end CondGeoVerif


end CGSource32

-- CGExactIndistinguishability
section CGSource33

open MeasureTheory ProjLikeRetr.Stiefel
open scoped Matrix ENNReal

namespace CondGeoVerif

set_option maxHeartbeats 1200000 in
theorem cg_eq_B_5_of_lowChaos (hChaos : cgLowChaosEstimate)
    {k D : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f : Vec k → Bool) (hf : Measurable f) (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (Q : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (PV : Matrix (Fin D) (Fin k) ℝ → ProbabilityMeasure (Vec (k + D) × Bool))
    (hPV : ∀ V ∈ stiefel D k,
      IsLabelLaw (PV V : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) (n : ℕ)
    (hn0 : j = 0 → (n : ℝ) ≤ Real.sqrt D / (100 * k))
    (hn1 : j = 1 → (n : ℝ) ≤ D / (100 * k ^ 2)) :
    let Pn := frameMixture (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
      (fun V => (PV V : Measure (Vec (k + D) × Bool))) n
    let Qn := Measure.pi (fun _ : Fin n => (Q : Measure (Vec (k + D) × Bool)))
    1 + chiSq Pn Qn = ∫ p, likKernel (Q : Measure (Vec (k + D) × Bool))
        (PV p.1 : Measure (Vec (k + D) × Bool)) (PV p.2 : Measure (Vec (k + D) × Bool)) ^ n
        ∂((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) ∧
    MarkovChainCLT.tvDist Pn Qn ≤ (1 / 2) * Real.sqrt (chiSq Pn Qn) ∧
    (1 / 2) * Real.sqrt (chiSq Pn Qn) < 1 / 6 := by
  intro Pn Qn
  obtain ⟨heq,htv,hm⟩ := cg_eq_B_5_first_two hη0 hη1 f hf j e he heE Q hQ PV hPV ν hν n
  let L : Measure (Matrix (Fin D) (Fin k) ℝ) := ν
  let K (a : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    likKernel (Q : Measure (Vec (k+D) × Bool)) (PV a.1 : Measure (Vec (k+D) × Bool)) (PV a.2 : Measure (Vec (k+D) × Bool))
  letI : IsProbabilityMeasure L := ν.prop
  have hs : ∀ᵐ u ∂L, u ∈ stiefel D k := ae_iff.mpr hν.1
  have hleft : ∀ᵐ a : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ ∂(L.prod L),
      a.1 ∈ stiefel D k := Measure.quasiMeasurePreserving_fst.ae hs
  have hright : ∀ᵐ a : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ ∂(L.prod L),
      a.2 ∈ stiefel D k := Measure.quasiMeasurePreserving_snd.ae hs
  have hK : ∀ᵐ a ∂(L.prod L), 0 ≤ K a ∧ |K a - 1| ≤ opNorm (a.1ᵀ*a.2)^((j:ℕ)+1) := by
    filter_upwards [hleft,hright] with a ha hb
    have H := cg_eq_B_4_of_lowChaos hChaos hk hη0 hη1 f hf j e he heE Q hQ
      a.1 a.2 ha hb (PV a.1) (PV a.2) (hPV _ ha) (hPV _ hb)
    exact ⟨H.2.2.2,H.2.2.1⟩
  have hbound := cg_haar_overlap_power_bound hk hkD ν hν K j n hn0 hn1 hK hm
  change 1 + chiSq Pn Qn = (∫ a, K a^n ∂(L.prod L)) at heq
  have hc : chiSq Pn Qn < 1/9 := by linarith
  refine ⟨heq,htv,?_⟩
  have hh : Real.sqrt (chiSq Pn Qn) < 1/3 :=
    (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/3)).mpr (by norm_num; linarith)
  linarith

end CondGeoVerif
end CGSource33

-- CGProtocolTV
section CGSource34

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_tv_event_le {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set X} (hA : MeasurableSet A) :
    |(P A).toReal-(Q A).toReal| ≤ MarkovChainCLT.tvDist P Q := by
  unfold MarkovChainCLT.tvDist
  apply le_csSup
  · use 1
    rintro r ⟨S,hS,rfl⟩
    have hP := ENNReal.toReal_mono (b := 1) ENNReal.one_ne_top (prob_le_one (μ := P) (s := S))
    have hQ := ENNReal.toReal_mono (b := 1) ENNReal.one_ne_top (prob_le_one (μ := Q) (s := S))
    simp only [ENNReal.toReal_one] at hP hQ
    exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := P S)],by linarith [ENNReal.toReal_nonneg (a := Q S)]⟩
  · exact ⟨A,hA,rfl⟩

set_option maxHeartbeats 850000 in
theorem cg_tv_event_prod_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) (C : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure C]
    {A : Set (X × Y)} (hA : MeasurableSet A) :
    |((P.prod C) A).toReal-((Q.prod C) A).toReal| ≤ MarkovChainCLT.tvDist P Q := by
  let S (y : Y) := (fun x : X => (x,y)) ⁻¹' A
  have hs (y : Y) : MeasurableSet (S y) := hA.preimage (measurable_id.prodMk measurable_const)
  have HI (M : Measure X) [IsProbabilityMeasure M] :
      ((M.prod C) A).toReal = ∫ y, (M (S y)).toReal ∂C := by
    have hMe : Measurable (fun y => M (S y)) := measurable_measure_prodMk_right hA
    have hN (y : Y) : M (S y) < ⊤ := measure_lt_top _ _
    rw [integral_toReal hMe.aemeasurable (Filter.Eventually.of_forall hN)]
    congr 1
    rw [Measure.prod_apply_symm hA]
  have hi (M : Measure X) [IsProbabilityMeasure M] :
      Integrable (fun y => (M (S y)).toReal) C := by
    have hMe : Measurable (fun y => M (S y)) := measurable_measure_prodMk_right hA
    apply Integrable.of_bound (ENNReal.measurable_toReal.comp hMe).aestronglyMeasurable 1
    filter_upwards [] with y
    change ‖(M (S y)).toReal‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono (b := 1) ENNReal.one_ne_top (prob_le_one (μ := M) (s := S y))
  rw [HI P,HI Q,← integral_sub (hi P) (hi Q)]
  change |∫ y, (P (S y)).toReal-(Q (S y)).toReal ∂C| ≤ _
  rw [← Real.norm_eq_abs]
  have H := norm_integral_le_of_norm_le_const (μ := C) (Filter.Eventually.of_forall (fun y => by
    change ‖(P (S y)).toReal-(Q (S y)).toReal‖ ≤ _
    rw [Real.norm_eq_abs]
    exact cg_tv_event_le P Q (hs y)))
  rw [show C.real univ = 1 by simp [Measure.real], mul_one] at H
  exact H

end CondGeoVerif
end CGSource34

-- CGProtocolMeasurable
section CGSource35

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

abbrev cgProtocolRuns {d : ℕ} (V : IVerifier d) := (Fin V.m → Vec d × Bool) × V.Ω

set_option maxHeartbeats 850000 in
theorem cg_protocol_answers_measurable {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2))
    (n : ℕ) (hn : n ≤ V.R) :
    Measurable (fun p : U × cgProtocolRuns V =>
      answersUpTo V (hon p.1) p.2.1 p.2.2 n hn) := by
  induction n with
  | zero =>
    exact measurable_pi_iff.mpr (fun i => Fin.elim0 i)
  | succ n ih =>
    let T := U × cgProtocolRuns V
    let prev (p : T) := answersUpTo V (hon p.1) p.2.1 p.2.2 n (Nat.le_of_succ_le hn)
    have hprev : Measurable prev := ih _
    let i : Fin V.R := ⟨n,hn⟩
    let qry (p : T) (j : Fin (n+1)) :=
      V.query ⟨j,lt_of_le_of_lt (Nat.le_of_lt_succ j.2) hn⟩ p.2.1 p.2.2
        (fun l => prev p ⟨l,lt_of_lt_of_le l.2 (Nat.le_of_lt_succ j.2)⟩)
    have hq : Measurable qry := by
      apply measurable_pi_iff.mpr
      intro j
      let J : Fin V.R := ⟨j,lt_of_le_of_lt (Nat.le_of_lt_succ j.2) hn⟩
      have hh : Measurable (fun p : T => fun l : Fin (J:ℕ) =>
          prev p ⟨l,lt_of_lt_of_le l.2 (Nat.le_of_lt_succ j.2)⟩) := by
        apply measurable_pi_iff.mpr
        intro l
        exact (measurable_pi_apply (⟨l,lt_of_lt_of_le l.2 (Nat.le_of_lt_succ j.2)⟩ : Fin n) :
          Measurable (fun v : Fin n → V.As => v ⟨l,lt_of_lt_of_le l.2 (Nat.le_of_lt_succ j.2)⟩)).comp hprev
      exact (V.query_meas J).comp (measurable_snd.prodMk hh)
    let z (p : T) := hon p.1 i (qry p)
    have hz : Measurable z := (hHon i).comp (measurable_fst.prodMk hq)
    apply measurable_pi_iff.mpr
    intro l
    refine Fin.lastCases ?_ (fun j => ?_) l
    · change Measurable (fun p : T => Fin.snoc (α := fun _ => V.As) (prev p) (z p) (Fin.last n))
      simpa only [Fin.snoc_last] using hz
    · change Measurable (fun p : T => Fin.snoc (α := fun _ => V.As) (prev p) (z p) (Fin.castSucc j))
      have H : Measurable (fun p : T => prev p j) := (measurable_pi_apply j).comp hprev
      simpa only [Fin.snoc_castSucc]

noncomputable def cg_protocol_pred {d : ℕ} (V : IVerifier d) {U : Type}
    (hon : U → Strategy V) (run : U × cgProtocolRuns V) : Vec d → Bool :=
  V.pred run.2.1 run.2.2 (answersUpTo V (hon run.1) run.2.1 run.2.2 V.R le_rfl)

noncomputable def cg_protocol_accept {d : ℕ} (V : IVerifier d) {U : Type}
    (hon : U → Strategy V) (run : U × cgProtocolRuns V) : Bool :=
  V.accept run.2.1 run.2.2 (answersUpTo V (hon run.1) run.2.1 run.2.2 V.R le_rfl)

theorem cg_protocol_accept_measurable {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2)) :
    Measurable (cg_protocol_accept V hon) :=
  V.accept_meas.comp (measurable_snd.prodMk (cg_protocol_answers_measurable V hon hHon V.R le_rfl))

theorem cg_protocol_pred_measurable {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2)) :
    Measurable (fun p : (U × cgProtocolRuns V) × Vec d => cg_protocol_pred V hon p.1 p.2) :=
  V.pred_meas.comp (((measurable_snd.prodMk
    (cg_protocol_answers_measurable V hon hHon V.R le_rfl)).comp measurable_fst).prodMk measurable_snd)

theorem cg_predictor_risk_measurable {d : ℕ} {U : Type} [MeasurableSpace U]
    (P : Measure (Vec d × Bool)) [SFinite P] (h : U → Vec d → Bool)
    (hh : Measurable (fun p : U × Vec d => h p.1 p.2)) :
    Measurable (fun u => risk P (h u)) := by
  let S : Set (U × (Vec d × Bool)) := {p | h p.1 p.2.1 ≠ p.2.2}
  have hS : MeasurableSet S := (measurableSet_eq_fun
    (hh.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (measurable_snd.comp measurable_snd)).compl
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hS)

theorem cg_outcome_eq_of_accept {d : ℕ} (V : IVerifier d) {U : Type} (hon : U → Strategy V)
    (run : U × cgProtocolRuns V) (h : cg_protocol_accept V hon run = true) :
    outcome V (hon run.1) run.2.1 run.2.2 = some (cg_protocol_pred V hon run) := by
  unfold cg_protocol_accept at h
  simp [outcome,h,cg_protocol_pred]

theorem cg_accept_pred_of_outcome {d : ℕ} (V : IVerifier d) {U : Type} (hon : U → Strategy V)
    (run : U × cgProtocolRuns V) (p : Vec d → Bool)
    (h : outcome V (hon run.1) run.2.1 run.2.2 = some p) :
    cg_protocol_accept V hon run = true ∧ cg_protocol_pred V hon run = p := by
  unfold outcome at h
  split at h
  · exact ⟨by assumption,Option.some.inj h⟩
  · simp at h

end CondGeoVerif
end CGSource35

-- CGProtocolHoldout
section CGSource36

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace CondGeoVerif

theorem cg_protocol_split_samples {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (m n : ℕ) :
    MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => X)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => X) finSumFinEquiv.symm))
      (Measure.pi (fun _ : Fin (m+n) => P))
      ((Measure.pi (fun _ : Fin m => P)).prod (Measure.pi (fun _ : Fin n => P))) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => P)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin n => P) finSumFinEquiv.symm)

noncomputable def cg_holdoutMean {X : Type*} {n : ℕ} (f : X → ℝ) (s : Fin n → X) : ℝ :=
  (∑ i, f (s i)) / n

set_option maxHeartbeats 850000 in
theorem cg_protocol_holdout_upper {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (f : X → ℝ) (hf : Measurable f)
    (h01 : ∀ x, f x ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) :
    (Measure.pi (fun _ : Fin n => P)).real {s | e ≤ cg_holdoutMean f s - ∫ x, f x ∂P} ≤
      Real.exp (-2*(n:ℝ)*e^2) := by
  let Q := Measure.pi (fun _ : Fin n => P)
  let a := ∫ x, f x ∂P
  let Z (i : Fin n) (s : Fin n → X) := f (s i)-a
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hi : iIndepFun Z Q :=
    iIndepFun_pi (fun i => (hf.sub_const a).aemeasurable)
  have hsub (i : Fin n) : HasSubgaussianMGF (Z i) (1/4) Q := by
    have H := hasSubgaussianMGF_of_mem_Icc
      ((hf.comp (measurable_pi_apply i)).aemeasurable : AEMeasurable (fun s : Fin n → X => f (s i)) Q)
      (Filter.Eventually.of_forall (fun s => h01 (s i)))
    have hm : MeasurePreserving (fun s : Fin n → X => s i) Q P :=
      measurePreserving_eval (μ := fun _ : Fin n => P) i
    have Hm := integral_map hm.measurable.aemeasurable
      (μ := Q) (f := f) (hf.aestronglyMeasurable)
    rw [hm.map_eq] at Hm
    have hmean : (∫ s : Fin n → X, f (s i) ∂Q) = a := Hm.symm
    simp only [Function.comp_apply] at H
    rw [hmean] at H
    norm_num at H
    exact H
  have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi (s := Finset.univ)
    (fun i _ => hsub i) (show 0 ≤ (n:ℝ)*e by positivity)
  have hs : {s : Fin n → X | e ≤ cg_holdoutMean f s - a} =
      {s | (n:ℝ)*e ≤ ∑ i, Z i s} := by
    ext s
    simp only [mem_setOf_eq,cg_holdoutMean,Z,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    constructor
    · intro hx
      have hh := (le_div_iff₀ hnR).mp (by linarith : e+a ≤ (∑ i, f (s i))/n)
      nlinarith
    · intro hx
      have hh : (e+a)*(n:ℝ) ≤ ∑ i, f (s i) := by nlinarith
      have hh' := (le_div_iff₀ hnR).mpr hh
      linarith
  change Q.real {s | e ≤ cg_holdoutMean f s - a} ≤ _
  rw [hs]
  refine H.trans_eq ?_
  congr 1
  simp only [NNReal.coe_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  push_cast
  field_simp [hnR.ne']
  <;> ring

theorem cg_protocol_holdout_lower {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (f : X → ℝ) (hf : Measurable f)
    (h01 : ∀ x, f x ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) :
    (Measure.pi (fun _ : Fin n => P)).real {s | e ≤ (∫ x, f x ∂P) - cg_holdoutMean f s} ≤
      Real.exp (-2*(n:ℝ)*e^2) := by
  let g (x : X) := 1-f x
  have hg : Measurable g := measurable_const.sub hf
  have hgr (x : X) : g x ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := h01 x
    exact ⟨sub_nonneg.mpr hu,sub_le_self 1 hl⟩
  have hi : (∫ x, g x ∂P) = 1 - ∫ x, f x ∂P := by
    unfold g
    rw [integral_sub (integrable_const _) (Integrable.of_mem_Icc 0 1 hf.aemeasurable
      (Filter.Eventually.of_forall h01))]
    simp
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm (s : Fin n → X) : cg_holdoutMean g s = 1-cg_holdoutMean f s := by
    unfold cg_holdoutMean g
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hnR]
    <;> ring
  have H := cg_protocol_holdout_upper P g hg hgr hn he
  simpa only [hm,hi,sub_sub_sub_cancel_left] using H

noncomputable def cg_protocol_loss {d : ℕ} (h : Vec d → Bool) (x : Vec d × Bool) : ℝ :=
  if h x.1 ≠ x.2 then 1 else 0

theorem cg_protocol_loss_measurable {d : ℕ} {h : Vec d → Bool} (hh : Measurable h) :
    Measurable (cg_protocol_loss h) := by
  unfold cg_protocol_loss
  exact Measurable.ite (measurableSet_eq_fun (hh.comp measurable_fst) measurable_snd).compl
    measurable_const measurable_const

theorem cg_protocol_loss_bounded {d : ℕ} (h : Vec d → Bool) (x : Vec d × Bool) :
    cg_protocol_loss h x ∈ Icc (0:ℝ) 1 := by
  unfold cg_protocol_loss
  split <;> norm_num

theorem cg_protocol_loss_risk {d : ℕ} (P : Measure (Vec d × Bool))
    (h : Vec d → Bool) (hm : Measurable h) :
    (∫ x, cg_protocol_loss h x ∂P) = risk P h := by
  let A : Set (Vec d × Bool) := {x | h x.1 ≠ x.2}
  have hA : MeasurableSet A := (measurableSet_eq_fun (hm.comp measurable_fst) measurable_snd).compl
  have H : cg_protocol_loss h = A.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases H : h x.1 ≠ x.2 <;> simp [H,cg_protocol_loss,A,Set.indicator]
  rw [H,integral_indicator hA, setIntegral_const]
  simp [risk,A,Measure.real]

theorem cg_holdout_size_arithmetic (g : ℝ) (hg : 0 < g) :
    let ell : ℕ := ⌈128*Real.log 24 / g^2⌉₊
    0 < ell ∧ Real.exp (-2*(ell:ℝ)*(g/4)^2) ≤ 1/24 := by
  intro ell
  have hg2 : 0 < g^2 := sq_pos_of_pos hg
  have hlog : 0 < Real.log 24 := Real.log_pos (by norm_num)
  have hl : 128*Real.log 24/g^2 ≤ (ell:ℝ) := Nat.le_ceil _
  have hx : 128*Real.log 24 ≤ (ell:ℝ)*g^2 := (div_le_iff₀ hg2).mp hl
  have he : (0:ℝ) < ell := lt_of_lt_of_le (by positivity) hl
  refine ⟨by exact_mod_cast he,?_⟩
  have H := Real.exp_le_exp.mpr (show -2*(ell:ℝ)*(g/4)^2 ≤ -Real.log 24 by nlinarith)
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<24)] at H
  simpa only [one_div] using H

end CondGeoVerif

end CGSource36

-- CGProtocolSeparation
section CGSource37

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_protocol_mixture_event {U X Y : Type*}
    [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure U) (C : Measure Y) [SFinite C] (T : U → Measure X)
    (hT : AEMeasurable T ν) {A : Set (X × Y)} (hA : MeasurableSet A) :
    ((ν.bind T).prod C) A = ∫⁻ u, ((T u).prod C) A ∂ν := by
  simp_rw [Measure.prod_apply hA]
  exact Measure.lintegral_bind hT (measurable_measure_prodMk_left hA).aemeasurable

theorem cg_protocol_mixture_event_upper {U X Y : Type*}
    [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure U) (C : Measure Y) [IsProbabilityMeasure ν] [SFinite C]
    (T : U → Measure X) (hT : AEMeasurable T ν) {A : Set (X × Y)} (hA : MeasurableSet A)
    (r : ℝ≥0∞) (hr : ∀ᵐ u ∂ν, ((T u).prod C) A ≤ r) :
    ((ν.bind T).prod C) A ≤ r := by
  rw [cg_protocol_mixture_event ν C T hT hA]
  exact (lintegral_mono_ae hr).trans_eq (by simp)

theorem cg_protocol_tv_sep {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) (C : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure C]
    {A : Set (X × Y)} (hA : MeasurableSet A)
    (hQ : ENNReal.ofReal (5/8) ≤ (Q.prod C) A)
    (hP : (P.prod C) A ≤ ENNReal.ofReal (3/8)) :
    1/4 ≤ MarkovChainCLT.tvDist P Q := by
  have H := cg_tv_event_prod_le P Q C hA
  have q := ENNReal.toReal_mono (measure_ne_top (Q.prod C) A) hQ
  have p := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
  rw [ENNReal.toReal_ofReal (by norm_num)] at q p
  linarith [(neg_le_abs (((P.prod C) A).toReal-((Q.prod C) A).toReal)).trans H]

end CondGeoVerif
end CGSource37

-- CGProtocolHoldoutReduction
section CGSource38

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace CondGeoVerif

theorem cg_protocol_sections_upper {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (M : Measure U) (P : Measure X) [IsProbabilityMeasure M] [IsProbabilityMeasure P]
    {A : Set (U × X)} (hA : MeasurableSet A) (δ : ℝ≥0∞)
    (h : ∀ u, P (Prod.mk u ⁻¹' A) ≤ δ) : (M.prod P) A ≤ δ := by
  rw [Measure.prod_apply hA]
  exact (lintegral_mono h).trans_eq (by simp)

theorem cg_protocol_real_to_measure_upper {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {A : Set X} {r : ℝ}
    (h : P.real A ≤ r) : P A ≤ ENNReal.ofReal r := by
  have H := ENNReal.ofReal_le_ofReal h
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top P A)] using H

set_option maxHeartbeats 850000 in
theorem cg_holdout_test_upper {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (M : Measure U) (P : Measure X) [IsProbabilityMeasure M] [IsProbabilityMeasure P]
    (ok : U → Bool) (ho : Measurable ok) (f : U → X → ℝ)
    (hf : Measurable (fun z : U × X => f z.1 z.2)) (h01 : ∀ u x, f u x ∈ Icc (0:ℝ) 1)
    {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) (t : ℝ) :
    let Q := Measure.pi (fun _ : Fin n => P)
    let A : Set (U × (Fin n → X)) := {p | ok p.1 = true ∧ t ≤ cg_holdoutMean (f p.1) p.2}
    let B : Set U := {u | ok u = true ∧ t-e < ∫ x, f u x ∂P}
    (M.prod Q) A ≤ M B + ENNReal.ofReal (Real.exp (-2*(n:ℝ)*e^2)) := by
  intro Q A B
  let W : Set (U × (Fin n → X)) :=
    {p | e ≤ cg_holdoutMean (f p.1) p.2 - ∫ x, f p.1 x ∂P}
  have hw : Measurable (fun p : U × (Fin n → X) => cg_holdoutMean (f p.1) p.2) := by
    unfold cg_holdoutMean
    refine (Finset.measurable_sum _ fun i _ => hf.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))).div_const _
  have hm : Measurable (fun u => ∫ x, f u x ∂P) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hW : MeasurableSet W := measurableSet_le measurable_const (hw.sub (hm.comp measurable_fst))
  have hs : A ⊆ (B ×ˢ univ) ∪ W := by
    intro p hp
    by_cases h : t-e < ∫ x, f p.1 x ∂P
    · exact Or.inl ⟨⟨hp.1,h⟩,mem_univ _⟩
    · exact Or.inr (show e ≤ cg_holdoutMean (f p.1) p.2 - ∫ x, f p.1 x ∂P by
        linarith [hp.2,le_of_not_gt h])
  have HU : (M.prod Q) W ≤ ENNReal.ofReal (Real.exp (-2*(n:ℝ)*e^2)) := by
    apply cg_protocol_sections_upper M Q hW
    intro u
    apply cg_protocol_real_to_measure_upper
    exact cg_protocol_holdout_upper P (f u) (hf.comp (measurable_const.prodMk measurable_id)) (h01 u) hn he
  calc
    _ ≤ (M.prod Q) ((B ×ˢ univ) ∪ W) := measure_mono hs
    _ ≤ (M.prod Q) (B ×ˢ univ) + (M.prod Q) W := measure_union_le _ _
    _ ≤ _ := by
      rw [Measure.prod_prod,measure_univ,mul_one]
      exact add_le_add_right HU _

set_option maxHeartbeats 850000 in
theorem cg_holdout_test_lower {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (M : Measure U) (P : Measure X) [IsProbabilityMeasure M] [IsProbabilityMeasure P]
    (ok : U → Bool) (ho : Measurable ok) (f : U → X → ℝ)
    (hf : Measurable (fun z : U × X => f z.1 z.2)) (h01 : ∀ u x, f u x ∈ Icc (0:ℝ) 1)
    {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) (t : ℝ)
    (hfloor : ∀ u, t+e ≤ ∫ x, f u x ∂P) :
    let Q := Measure.pi (fun _ : Fin n => P)
    let A : Set (U × (Fin n → X)) := {p | ok p.1 = true ∧ t ≤ cg_holdoutMean (f p.1) p.2}
    M {u | ok u = true} ≤ (M.prod Q) A + ENNReal.ofReal (Real.exp (-2*(n:ℝ)*e^2)) := by
  intro Q A
  let B : Set U := {u | ok u = true}
  let W : Set (U × (Fin n → X)) :=
    {p | e ≤ (∫ x, f p.1 x ∂P) - cg_holdoutMean (f p.1) p.2}
  have hw : Measurable (fun p : U × (Fin n → X) => cg_holdoutMean (f p.1) p.2) := by
    unfold cg_holdoutMean
    refine (Finset.measurable_sum _ fun i _ => hf.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))).div_const _
  have hm : Measurable (fun u => ∫ x, f u x ∂P) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hW : MeasurableSet W := measurableSet_le measurable_const ((hm.comp measurable_fst).sub hw)
  have hs : B ×ˢ univ ⊆ A ∪ W := by
    intro p hp
    by_cases h : t ≤ cg_holdoutMean (f p.1) p.2
    · exact Or.inl ⟨hp.1,h⟩
    · exact Or.inr (show e ≤ (∫ x, f p.1 x ∂P) - cg_holdoutMean (f p.1) p.2 by
        linarith [hfloor p.1,le_of_not_ge h])
  have HU : (M.prod Q) W ≤ ENNReal.ofReal (Real.exp (-2*(n:ℝ)*e^2)) := by
    apply cg_protocol_sections_upper M Q hW
    intro u
    apply cg_protocol_real_to_measure_upper
    exact cg_protocol_holdout_lower P (f u) (hf.comp (measurable_const.prodMk measurable_id)) (h01 u) hn he
  calc
    _ = (M.prod Q) (B ×ˢ univ) := by rw [Measure.prod_prod,measure_univ,mul_one]
    _ ≤ (M.prod Q) (A ∪ W) := measure_mono hs
    _ ≤ (M.prod Q) A + (M.prod Q) W := measure_union_le _ _
    _ ≤ _ := add_le_add_right HU _

end CondGeoVerif
end CGSource38

-- CGConstantCertificate
section CGSource39

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_event_disagreement_certificate {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {R E T : Set X} (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hT : MeasurableSet T) {η τ ξ : ℝ}
    (htest : P.real (R ∩ T) ≤ η * P.real T + τ)
    (hbench : 2 * (η * P.real T + P.real (E \ T)) - P.real E ≤ ξ) :
    2 * P.real (R ∩ E) - P.real E ≤ 2*τ + ξ := by
  have H : R ∩ E ⊆ (R ∩ T) ∪ (E \ T) := by
    rintro x ⟨hxR,hxE⟩
    by_cases h : x ∈ T
    · exact Or.inl ⟨hxR,h⟩
    · exact Or.inr ⟨hxE,h⟩
  have H' := (measureReal_mono (μ := P) H).trans (measureReal_union_le (μ := P) _ _)
  linarith

theorem cg_risk_disagreement_events {d : ℕ} (P : Measure (Vec d × Bool))
    [IsProbabilityMeasure P] (f g : Vec d → Bool) (hf : Measurable f) (hg : Measurable g) :
    risk P f - risk P g =
      2 * P.real ({x | f x.1 ≠ x.2} ∩ {x | f x.1 ≠ g x.1}) - P.real {x | f x.1 ≠ g x.1} := by
  let R : Set (Vec d × Bool) := {x | f x.1 ≠ x.2}
  let E : Set (Vec d × Bool) := {x | f x.1 ≠ g x.1}
  let S : Set (Vec d × Bool) := {x | g x.1 ≠ x.2}
  have hR : MeasurableSet R := (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd).compl
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_fst)).compl
  have hS : S = (R \ E) ∪ (E \ R) := by
    ext x
    change (g x.1 ≠ x.2) ↔ ((f x.1 ≠ x.2 ∧ ¬f x.1 ≠ g x.1) ∨ (f x.1 ≠ g x.1 ∧ ¬f x.1 ≠ x.2))
    cases f x.1 <;> cases g x.1 <;> cases x.2 <;> decide
  have hU : E = (R ∩ E) ∪ (E \ R) := by
    ext x
    by_cases h : x ∈ R <;> simp [h]
  have hV : R = (R ∩ E) ∪ (R \ E) := by
    ext x
    by_cases h : x ∈ E <;> simp [h]
  have hd1 : Disjoint (R \ E) (E \ R) := Set.disjoint_left.mpr fun x h h' => h.2 h'.1
  have hd2 : Disjoint (R ∩ E) (E \ R) := Set.disjoint_left.mpr fun x h h' => h'.2 h.1
  have hd3 : Disjoint (R ∩ E) (R \ E) := Set.disjoint_left.mpr fun x h h' => h'.2 h.2
  have HM1 : P.real S = P.real (R \ E) + P.real (E \ R) := by
    rw [hS,measureReal_union hd1 (hE.diff hR)]
  have HM2 : P.real E = P.real (R ∩ E) + P.real (E \ R) := by
    conv_lhs => rw [hU]
    exact measureReal_union hd2 (hE.diff hR)
  have HM3 : P.real R = P.real (R ∩ E) + P.real (R \ E) := by
    conv_lhs => rw [hV]
    exact measureReal_union hd3 (hR.diff hE)
  change P.real R - P.real S = 2 * P.real (R ∩ E) - P.real E
  linarith

theorem cg_risk_test_certificate {d : ℕ} (P : Measure (Vec d × Bool))
    [IsProbabilityMeasure P] (f g : Vec d → Bool) (hf : Measurable f) (hg : Measurable g)
    {T : Set (Vec d)} (hT : MeasurableSet T) {η τ ξ : ℝ}
    (htest : P.real {x | f x.1 ≠ x.2 ∧ x.1 ∈ T} ≤ η * P.real (Prod.fst ⁻¹' T) + τ)
    (hbench : 2 * (η * P.real (Prod.fst ⁻¹' T) + P.real {x | f x.1 ≠ g x.1 ∧ x.1 ∉ T}) -
      P.real {x | f x.1 ≠ g x.1} ≤ ξ) :
    risk P f - risk P g ≤ 2*τ + ξ := by
  rw [cg_risk_disagreement_events P f g hf hg]
  exact cg_event_disagreement_certificate P
    (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd).compl
    (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_fst)).compl
    (measurable_fst hT) htest hbench

theorem cg_constant_benchmark_robust {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {E F T : Set X}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hT : MeasurableSet T) {η : ℝ} :
    2 * (η * P.real T + P.real (E \ T)) - P.real E ≤
      2 * (η * P.real T + P.real (F \ T)) - P.real F +
        P.real ((E \ F) ∪ (F \ E)) := by
  classical
  let A := (E \ F) \ T
  let B := (F \ E) ∩ T
  have ha : E \ T ⊆ (F \ T) ∪ A := by
    rintro x ⟨hx,ht⟩
    by_cases h : x ∈ F
    · exact Or.inl ⟨h,ht⟩
    · exact Or.inr ⟨⟨hx,h⟩,ht⟩
  have hb : F ∩ T ⊆ (E ∩ T) ∪ B := by
    rintro x ⟨hx,ht⟩
    by_cases h : x ∈ E
    · exact Or.inl ⟨h,ht⟩
    · exact Or.inr ⟨⟨hx,h⟩,ht⟩
  have h1 := (measureReal_mono (μ := P) ha).trans (measureReal_union_le (μ := P) _ _)
  have h2 := (measureReal_mono (μ := P) hb).trans (measureReal_union_le (μ := P) _ _)
  have hd : Disjoint A B := Set.disjoint_left.mpr fun x ha hb => ha.2 hb.2
  have h3 : P.real A + P.real B ≤ P.real ((E \ F) ∪ (F \ E)) := by
    rw [← measureReal_union hd ((hF.diff hE).inter hT)]
    exact measureReal_mono (fun _ hx => hx.elim (fun ha => Or.inl ha.1) (fun hb => Or.inr hb.1))
  have hc {S : Set X} (hS : MeasurableSet S) : P.real S = P.real (S ∩ T) + P.real (S \ T) := by
    have H : S = (S ∩ T) ∪ (S \ T) := by
      ext x
      by_cases h : x ∈ T <;> simp [h]
    conv_lhs => rw [H]
    exact measureReal_union (Set.disjoint_left.mpr fun _ h h' => h'.2 h.2) (hS.diff hT)
  linarith [hc hE,hc hF]

end CondGeoVerif

end CGSource39

-- CGHilbertMomentsCompact
section CGSource40


open Set Metric
open scoped RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_weak_hilbert_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (R : ℝ) :
    IsCompact ((toWeakSpace ℝ E) '' closedBall (0:E) R) := by
  let T (f : WeakDual ℝ E) : WeakSpace ℝ E :=
    toWeakSpace ℝ E ((InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual f))
  have hm : Continuous T := by
    apply WeakBilin.continuous_of_continuous_eval
    intro g
    let x := (InnerProductSpace.toDual ℝ E).symm g
    have H (f : WeakDual ℝ E) :
        g ((InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual f)) = f x := by
      rw [← InnerProductSpace.toDual_symm_apply,real_inner_comm,InnerProductSpace.toDual_symm_apply]
      rfl
    change Continuous (fun f : WeakDual ℝ E => g ((InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual f)))
    simp_rw [H]
    exact WeakDual.eval_continuous x
  have HC := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) R).image hm
  convert HC using 1
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨StrongDual.toWeakDual ((InnerProductSpace.toDual ℝ E) z),?_,?_⟩
    · change (InnerProductSpace.toDual ℝ E) z ∈ closedBall (0 : StrongDual ℝ E) R
      simpa only [Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map] using hz
    · simp [T]
  · rintro ⟨f,hf,rfl⟩
    refine ⟨(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual f),?_,rfl⟩
    simp only [mem_preimage,Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map] at hf ⊢
    exact hf

theorem cg_protocol_weak_hilbert_compact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} (hc : Convex ℝ S) (hs : IsClosed S)
    {R : ℝ} (hb : S ⊆ closedBall (0:E) R) : IsCompact ((toWeakSpace ℝ E) '' S) := by
  have H : IsClosed ((toWeakSpace ℝ E) '' S) := by
    have h := hc.toWeakSpace_closure ℝ
    rw [hs.closure_eq] at h
    rw [h]
    exact isClosed_closure
  exact (cg_protocol_weak_hilbert_ball R).of_isClosed_subset H (Set.image_mono hb)

theorem cg_protocol_hilbert_moment_compact {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} (hc : Convex ℝ S) (hs : IsClosed S)
    {R : ℝ} (hb : S ⊆ closedBall (0:E) R) (F : I → StrongDual ℝ E) :
    IsCompact ((fun x i => F i x) '' S) := by
  let G (x : WeakSpace ℝ E) (i : I) := F i ((toWeakSpace ℝ E).symm x)
  have hg : Continuous G := continuous_pi fun i =>
    WeakBilin.eval_continuous (topDualPairing ℝ E).flip (F i)
  have H := (cg_protocol_weak_hilbert_compact hc hs hb).image hg
  rw [Set.image_image] at H
  exact H

end CondGeoVerif
end CGSource40

-- CGL2ClipBox
section CGSource41


open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace CondGeoVerif

abbrev cgL2 {X : Type*} [MeasurableSpace X] (P : Measure X) := Lp ℝ 2 P

noncomputable def cgL2Box {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] :
    Set (cgL2 P) := Icc 0 (Lp.const 2 P 1)

theorem cg_protocol_clip_memLp {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (e : X → ℝ) (he : Measurable e) (h01 : ∀ x, 0 ≤ e x ∧ e x ≤ 1) :
    MemLp e 2 P :=
  (memLp_const (1:ℝ)).of_le he.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => by
    simpa [Real.norm_eq_abs,abs_of_nonneg (h01 x).1] using (h01 x).2))

theorem cg_protocol_L2Box_ae {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (e : cgL2 P) :
    e ∈ cgL2Box P ↔ ∀ᵐ x ∂P, 0 ≤ e x ∧ e x ≤ 1 := by
  constructor
  · intro h
    filter_upwards [(Lp.coeFn_nonneg e).2 h.1, (Lp.coeFn_le _ _).2 h.2, Lp.coeFn_const (p:=2) (μ:=P) (1:ℝ)] with x xlo xhi h1
    rw [h1] at xhi
    exact ⟨xlo,xhi⟩
  · intro h
    refine ⟨(Lp.coeFn_nonneg e).1 (h.mono fun _ hx => hx.1),(Lp.coeFn_le _ _).1 ?_⟩
    filter_upwards [h,Lp.coeFn_const (p:=2) (μ:=P) (1:ℝ)] with x hx h1
    exact h1.symm ▸ hx.2

theorem cg_protocol_L2Box_toLp {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {e : X → ℝ} (he : Measurable e) (h01 : ∀ x, 0 ≤ e x ∧ e x ≤ 1) :
    (cg_protocol_clip_memLp P e he h01).toLp e ∈ cgL2Box P := by
  apply (cg_protocol_L2Box_ae P _).2
  filter_upwards [MemLp.coeFn_toLp (cg_protocol_clip_memLp P e he h01)] with x hx
  exact hx.symm ▸ h01 x

theorem cg_protocol_L2Box_repr {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (u : cgL2 P) (hu : u ∈ cgL2Box P) :
    ∃ e : X → ℝ, Measurable e ∧ (∀ x, 0 ≤ e x ∧ e x ≤ 1) ∧ u =ᵐ[P] e := by
  let g := (Lp.aestronglyMeasurable u).aemeasurable.mk u
  have hg : Measurable g := (Lp.aestronglyMeasurable u).aemeasurable.measurable_mk
  let e (x : X) := min 1 (max 0 (g x))
  have h : (u : X → ℝ) =ᵐ[P] g := (Lp.aestronglyMeasurable u).aemeasurable.ae_eq_mk
  refine ⟨e, measurable_const.min (measurable_const.max hg),fun _ => ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩,?_⟩
  filter_upwards [h,(cg_protocol_L2Box_ae P u).1 hu] with x hx hb
  dsimp [e]
  rw [← hx,max_eq_right hb.1,min_eq_right hb.2]

theorem cg_protocol_L2Box_compact {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] :
    Convex ℝ (cgL2Box P) ∧ IsClosed (cgL2Box P) ∧ cgL2Box P ⊆ closedBall (0:cgL2 P) 1 := by
  refine ⟨?_,isClosed_Icc,?_⟩
  · intro x hx y hy a b ha hb hab
    apply (cg_protocol_L2Box_ae P _).2
    filter_upwards [(cg_protocol_L2Box_ae P _).1 hx,(cg_protocol_L2Box_ae P _).1 hy,
      Lp.coeFn_add (a • x) (b • y),Lp.coeFn_smul a x,Lp.coeFn_smul b y] with p hx hy hadd has hbs
    rw [hadd]
    change 0 ≤ (a • x) p + (b • y) p ∧ (a • x) p + (b • y) p ≤ 1
    rw [has,hbs]
    change 0 ≤ a * x p + b*y p ∧ a*x p+b*y p ≤ 1
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      (add_le_add (mul_le_of_le_one_right ha hx.2) (mul_le_of_le_one_right hb hy.2)).trans_eq hab⟩
  · intro e he
    have H : ‖e‖ ≤ ‖Lp.const 2 P (1:ℝ)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(cg_protocol_L2Box_ae P e).1 he,Lp.coeFn_const (p:=2) (μ:=P) (1:ℝ)] with p hp h
      rw [h]
      simpa only [Real.norm_eq_abs,abs_of_nonneg hp.1,Function.const_apply,abs_one] using hp.2
    rw [Lp.norm_const] at H
    · simpa using H
    · norm_num

end CondGeoVerif
end CGSource41

-- CGCompactSupport
section CGSource42


open Set Metric
open scoped RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_max_fiber {E : Type*} [TopologicalSpace E] [T2Space E]
    {S : Set (E × ℝ)} (hS : IsCompact S) (b : E)
    (hb : ∃ t, (b,t) ∈ S) :
    ∃ t, (b,t) ∈ S ∧ ∀ y, (b,y) ∈ S → y ≤ t := by
  let T := S ∩ (Prod.fst ⁻¹' ({b} : Set E))
  have hT : IsCompact T := hS.inter_right ((isClosed_singleton : IsClosed ({b} : Set E)).preimage continuous_fst)
  obtain ⟨v,hv⟩ := hb
  obtain ⟨p,hp,hmax⟩ := hT.exists_isMaxOn (show T.Nonempty from ⟨(b,v),hv,rfl⟩) (by fun_prop : ContinuousOn Prod.snd T)
  refine ⟨p.2,?_,fun y hy => hmax (show (b,y) ∈ T from ⟨hy,rfl⟩)⟩
  have H : p.1 = b := hp.2
  simpa [← H] using hp.1

theorem cg_protocol_approx_fiber_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (E × ℝ)} (hS : IsClosed S) (hc : Convex ℝ S) (b : E)
    {t ε : ℝ} (hb : (b,t) ∈ S) (ht : ∀ y, (b,y) ∈ S → y ≤ t) (hε : 0 < ε) :
    ∃ f : StrongDual ℝ E, ∀ q ∈ S, q.2 + f (q.1-b) ≤ t + ε := by
  have hnb : (b,t+ε) ∉ S := fun h => (not_le_of_gt (lt_add_of_pos_right _ hε)) (ht _ h)
  obtain ⟨L,a,ha,ha'⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℝ) hc hS hnb
  change a < L (b,t+ε) at ha'
  let c := L (0,1)
  let A : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have he (p : E × ℝ) : L p = A p.1 + p.2*c := by
    have H : p = (p.1,0) + p.2 • (0,1) := by ext <;> simp
    rw [H,map_add,map_smul]
    change L (p.1,0) + p.2 * L (0,1) = _
    simp [A,c]
  have hcp : 0 < c := by
    have H := ha (b,t) hb
    change L (b,t) < a at H
    rw [he] at H ha'
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hε.le h]
  refine ⟨c⁻¹ • A,fun q hq => ?_⟩
  have H := ha q hq
  change L q < a at H
  rw [he] at H ha'
  have H' : c * (q.2 + (c⁻¹ • A) (q.1-b)) ≤ c*(t+ε) := by
    rw [map_sub]
    change c*(q.2 + (c⁻¹ * A q.1 - c⁻¹ * A b)) ≤ _
    have hcc : c*c⁻¹ = 1 := mul_inv_cancel₀ hcp.ne'
    calc
      _ = c*q.2 + (A q.1-A b) := by
        rw [mul_add,mul_sub,← mul_assoc,← mul_assoc,hcc,one_mul,one_mul]
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left H' hcp

end CondGeoVerif
end CGSource42

-- CGCoupling
section CGSource43

open Set MeasureTheory
open scoped ENNReal NNReal

/-- Two variables with the same marginal can disagree in label only by
entering a small exceptional set or by being separated by a fixed distance. -/
theorem cg_compact_coupling {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
    (f : Y → Bool) (hf : Measurable f) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
      (u v : X → Y), Measurable u → Measurable v →
      μ.map u = ν → μ.map v = ν →
      μ {x | f (u x) ≠ f (v x)} ≤ (ε + ε) + (ε + ε) +
        μ {x | (r : ℝ≥0∞) < edist (u x) (v x)} := by
  let A : Set Y := f ⁻¹' {false}
  let B : Set Y := f ⁻¹' {true}
  have hA : MeasurableSet A := hf (measurableSet_singleton _)
  have hB : MeasurableSet B := hf (measurableSet_singleton _)
  obtain ⟨K, hKA, hK, hδK⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top ν A) he
  obtain ⟨L, hLB, hL, hδL⟩ := hB.exists_isCompact_sdiff_lt (measure_ne_top ν B) he
  have hdis : Disjoint K L := by
    refine Set.disjoint_left.mpr ?_
    intro x hxK hxL
    have h0 : f x = false := hKA hxK
    have h1 : f x = true := hLB hxL
    simp [h0] at h1
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist hK hL.isClosed hdis
  let bad : Set Y := (K ∪ L)ᶜ
  have hbad : MeasurableSet bad := (hK.isClosed.measurableSet.union hL.isClosed.measurableSet).compl
  have hsmall : ν bad ≤ ε + ε := by
    have hib : bad ⊆ (A \ K) ∪ (B \ L) := by
      intro x hx
      have hk : x ∉ K ∧ x ∉ L := by simpa [bad] using hx
      cases hfx : f x
      · exact Or.inl ⟨hfx, hk.1⟩
      · exact Or.inr ⟨hfx, hk.2⟩
    exact (measure_mono hib).trans ((measure_union_le _ _).trans (add_le_add hδK.le hδL.le))
  refine ⟨r, hr, ?_⟩
  intro X _ μ u v hu hv hum hvm
  have hsub : {x | f (u x) ≠ f (v x)} ⊆
      (u ⁻¹' bad ∪ v ⁻¹' bad) ∪ {x | (r : ℝ≥0∞) < edist (u x) (v x)} := by
    intro x hx
    by_cases hux : u x ∈ bad
    · exact Or.inl (Or.inl hux)
    by_cases hvx : v x ∈ bad
    · exact Or.inl (Or.inr hvx)
    have hux' : u x ∈ K ∨ u x ∈ L := by exact not_not.mp hux
    have hvx' : v x ∈ K ∨ v x ∈ L := by exact not_not.mp hvx
    change f (u x) ≠ f (v x) at hx
    rcases hux' with huK | huL <;> rcases hvx' with hvK | hvL
    · exact (hx ((show f (u x) = false from hKA huK).trans
        (show f (v x) = false from hKA hvK).symm)).elim
    · exact Or.inr (hsep _ huK _ hvL)
    · apply Or.inr
      change (r : ℝ≥0∞) < edist (u x) (v x)
      rw [edist_comm]
      exact hsep _ hvK _ huL
    · exact (hx ((show f (u x) = true from hLB huL).trans
        (show f (v x) = true from hLB hvL).symm)).elim
  have hx : μ (u ⁻¹' bad) = ν bad := by rw [← hum, Measure.map_apply hu hbad]
  have hy : μ (v ⁻¹' bad) = ν bad := by rw [← hvm, Measure.map_apply hv hbad]
  have hp : μ (u ⁻¹' bad ∪ v ⁻¹' bad) ≤ (ε + ε) + (ε + ε) := by
    calc
      _ ≤ μ (u ⁻¹' bad) + μ (v ⁻¹' bad) := measure_union_le _ _
      _ = ν bad + ν bad := congrArg₂ (· + ·) hx hy
      _ ≤ _ := add_le_add hsmall hsmall
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add hp le_rfl))

end CGSource43

-- CGModulus
section CGSource44

open Set Filter
open scoped Topology

/-- Uniform small-scale control of bounded nonnegative values produces a
monotone envelope, with no restriction on the size of the index type. -/
theorem boundedEnvelope_of_uniform {I : Type*} (r p : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i, r i ≤ δ → p i ≤ ε) :
    ∃ ω : ℝ → ℝ, MonotoneOn ω (Ici 0) ∧ (∀ s : ℝ, 0 ≤ s → 0 ≤ ω s ∧ ω s ≤ 1) ∧
      Tendsto ω (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      ∀ i s, r i ≤ s → p i ≤ ω s := by
  let values (s : ℝ) : Set ℝ := {0} ∪ {x | ∃ i : I, r i ≤ s ∧ p i = x}
  have hzero (s : ℝ) : 0 ∈ values s := Or.inl (by simp)
  have hnonempty (s : ℝ) : (values s).Nonempty := ⟨0, hzero s⟩
  have hnested {s t : ℝ} (hst : s ≤ t) : values s ⊆ values t := by
    rintro x (hx | ⟨i, hi, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨i, hi.trans hst, rfl⟩
  have hbound (s : ℝ) : BddAbove (values s) := by
    refine ⟨1, ?_⟩
    rintro x (hx | ⟨i, hi, rfl⟩)
    · have h : x = 0 := hx
      simp [h]
    · exact (hp i).2
  have hlow (s : ℝ) : 0 ≤ sSup (values s) := le_csSup (hbound s) (hzero s)
  refine ⟨fun s => sSup (values s), ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    exact csSup_le_csSup (hbound t) (hnonempty s) (hnested hst)
  · intro s _
    refine ⟨hlow s, csSup_le (hnonempty s) ?_⟩
    exact (hbound s).elim fun b hb => by
      rintro x (hx | ⟨i, hi, rfl⟩)
      · have h : x = 0 := hx
        simp [h]
      · exact (hp i).2
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδp⟩ := hu (ε / 2) (by linarith)
    have hball : Metric.ball (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)
    filter_upwards [hball] with s hs
    have hs' : s ≤ δ := by
      have hh := Metric.mem_ball.mp hs
      rw [Real.dist_eq, sub_zero] at hh
      exact (le_abs_self s).trans hh.le
    have hupper : sSup (values s) ≤ ε / 2 := by
      refine csSup_le (hnonempty s) ?_
      rintro x (hx | ⟨i, hi, rfl⟩)
      · have h : x = 0 := hx
        linarith
      · exact hδp i (hi.trans hs')
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlow s)]
    linarith
  · intro i s h
    exact le_csSup (hbound s) (Or.inr ⟨i, h, rfl⟩)

end CGSource44

-- CGExactA3
section CGSource45

open MeasureTheory ProjLikeRetr.Stiefel
open scoped Matrix ENNReal NNReal Topology

namespace CondGeoVerif

/-- **Lemma A.3 (Dimension-independent disagreement modulus)** (Chen, *The Conditional Geometry of
Statistical Verification*, manuscript, October 2026, sha256 07a66d18…, p.15 = PDF p.18). For a
Borel rule `f : ℝᵏ → {−1, 1}` there is a nondecreasing `ω_f : [0, ∞) → [0, 1]` with
`ω_f(s) → 0` as `s ↓ 0` such that, in every ambient dimension `d`, orthonormal `k`-frames `W, W'`
satisfy `P{f(WᵀX) ≠ f(W'ᵀX)} ≤ ω_f(‖W − W'‖_F)`, `X ∼ N(0, I_d)`. Consequently a Euclidean
`ρ`-net of a set of orthonormal frames is a prediction-disagreement `ω_f(ρ)`-net.

**Formalization Note** `ω_f` is chosen before `d`. The net clause is stated for every set of
orthonormal frames and every net of orthonormal frames, compact or not. -/
theorem lemma_A_3 {k : ℕ} (f : Vec k → Bool) (hf : Measurable f) :
    ∃ ω : ℝ → ℝ, MonotoneOn ω (Set.Ici 0) ∧ (∀ s : ℝ, 0 ≤ s → 0 ≤ ω s ∧ ω s ≤ 1) ∧
      Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ d : ℕ, ∀ W ∈ stiefel d k, ∀ W' ∈ stiefel d k,
        (gauss d {x | frameRule f W x ≠ frameRule f W' x}).toReal ≤ ω (frob (W - W'))) ∧
      (∀ d : ℕ, ∀ S Net : Set (Matrix (Fin d) (Fin k) ℝ), S ⊆ stiefel d k → Net ⊆ stiefel d k →
        ∀ ρ : ℝ, 0 ≤ ρ → (∀ W ∈ S, ∃ W' ∈ Net, frob (W - W') ≤ ρ) →
          ∀ W ∈ S, ∃ W' ∈ Net,
            (gauss d {x | frameRule f W x ≠ frameRule f W' x}).toReal ≤ ω ρ) := by
  let I := Σ d : ℕ, {W : Matrix (Fin d) (Fin k) ℝ // W ∈ stiefel d k} ×
    {W : Matrix (Fin d) (Fin k) ℝ // W ∈ stiefel d k}
  let r : I → ℝ := fun i => frob (i.2.1.val - i.2.2.val)
  let p : I → ℝ := fun i =>
    (gauss i.1 {x | frameRule f i.2.1.val x ≠ frameRule f i.2.2.val x}).toReal
  have hr (i : I) : 0 ≤ r i := Real.sqrt_nonneg _
  have hp (i : I) : 0 ≤ p i ∧ p i ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    change (gauss i.1 _).toReal ≤ 1
    rw [← ENNReal.toReal_one]
    apply ENNReal.toReal_mono (by simp)
    calc
      _ ≤ gauss i.1 Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i, r i ≤ δ → p i ≤ ε := by
    intro ε hε
    let a := ENNReal.ofReal (ε / 8)
    have ha : a ≠ 0 := by
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
    obtain ⟨b, hb, hcouple⟩ := cg_compact_coupling (gauss k) f hf ha
    let δ := (b : ℝ) * Real.sqrt (ε / 2)
    have hb' : (0 : ℝ) < (b : ℝ) := hb
    have hδ : 0 < δ := mul_pos hb' (Real.sqrt_pos.mpr (by linarith))
    refine ⟨δ, hδ, ?_⟩
    intro i hi
    let W := i.2.1.val
    let W' := i.2.2.val
    have hm := hcouple (gauss i.1) (matVec Wᵀ) (matVec W'ᵀ)
      (cg_matVec_continuous Wᵀ).measurable (cg_matVec_continuous W'ᵀ).measurable
      (cg_gauss_frame_map i.2.1.property) (cg_gauss_frame_map i.2.2.property)
    have hsq : frob (W - W') ^ 2 ≤ δ ^ 2 := by
      change frob (W - W') ≤ δ at hi
      have hh : 0 ≤ frob (W - W') := Real.sqrt_nonneg _
      nlinarith
    have htail : frob (W - W') ^ 2 / (b : ℝ)^2 ≤ ε / 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ δ ^ 2 := hsq
        _ = _ := by dsimp only [δ]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hbound := hm.trans (add_le_add le_rfl
      ((cg_frame_tail W W' hb).trans (ENNReal.ofReal_le_ofReal htail)))
    change (gauss i.1 {x | f (matVec Wᵀ x) ≠ f (matVec W'ᵀ x)}).toReal ≤ ε
    have htotal : (a + a) + (a + a) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
      dsimp [a]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1 <;> ring
    rw [htotal] at hbound
    simpa [ENNReal.toReal_ofReal (le_of_lt hε)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  obtain ⟨ω, hmono, hb, hlim, henvelope⟩ := boundedEnvelope_of_uniform r p hr hp hu
  refine ⟨ω, hmono, hb, hlim, ?_, ?_⟩
  · intro d W hW W' hW'
    exact henvelope ⟨d, ⟨⟨W, hW⟩, ⟨W', hW'⟩⟩⟩ _ le_rfl
  · intro d S Net hS hN ρ hρ hnet W hW
    obtain ⟨W', hm, hd⟩ := hnet W hW
    exact ⟨W', hm, henvelope ⟨d, ⟨⟨W, hS hW⟩, ⟨W', hN hm⟩⟩⟩ ρ hd⟩

end CondGeoVerif


end CGSource45

-- CGProjectionNet
section CGSource46

open MeasureTheory Set Filter ProjLikeRetr.Stiefel
open scoped Matrix Topology

namespace CondGeoVerif

noncomputable def cgDisagreement {d : ℕ} (f g : Vec d → Bool) : ℝ :=
  (gauss d).real {x | f x ≠ g x}

theorem cg_disagreement_triangle {d : ℕ} (f g h : Vec d → Bool) :
    cgDisagreement f h ≤ cgDisagreement f g + cgDisagreement g h := by
  let A : Set (Vec d) := {x | f x ≠ g x}
  let B : Set (Vec d) := {x | g x ≠ h x}
  have hh : {x | f x ≠ h x} ⊆ A ∪ B := by
    intro x hx
    by_cases hfg : f x = g x
    · exact Or.inr (fun hgh => hx (hfg.trans hgh))
    · exact Or.inl hfg
  have H := (measure_mono (μ := gauss d) hh).trans (measure_union_le A B)
  have htop : gauss d A + gauss d B ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have hr := ENNReal.toReal_mono htop H
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
  exact hr

theorem cg_projected_rule_disagreement {d k : ℕ} (f g : Vec k → Bool)
    (hf : Measurable f) (hg : Measurable g) {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) :
    cgDisagreement (frameRule f W) (frameRule g W) = cgDisagreement f g := by
  have hme : MeasurableSet {z : Vec k | f z ≠ g z} := (measurableSet_eq_fun hf hg).compl
  have H : {x | frameRule f W x ≠ frameRule g W x} =
      matVec Wᵀ ⁻¹' {z | f z ≠ g z} := rfl
  unfold cgDisagreement Measure.real
  rw [H, ← Measure.map_apply (cg_matVec_continuous Wᵀ).measurable hme, cg_gauss_frame_map hW]

private theorem cg_fixed_scale {k : ℕ} (f : Vec k → Bool) (hf : Measurable f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℕ, ∀ W ∈ stiefel d k, ∀ V ∈ stiefel d k,
      frob (W-V) ≤ r → cgDisagreement (frameRule f W) (frameRule f V) ≤ ε := by
  obtain ⟨ω, hmono, hb, hlim, hpoint, _⟩ := lemma_A_3 f hf
  have hs : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), ω s < ε :=
    hlim.eventually (gt_mem_nhds hε)
  obtain ⟨s, hspos, hsmall⟩ : ∃ s ∈ Ioi (0 : ℝ), ω s < ε := by
    have H := hs.and self_mem_nhdsWithin
    obtain ⟨s, hp, hs⟩ := H.exists
    exact ⟨s, hs, hp⟩
  refine ⟨s, hspos, ?_⟩
  intro d W hW V hV hd
  have hsI : s ∈ Ici (0 : ℝ) := le_of_lt (show 0 < s from hspos)
  have hdI : frob (W-V) ∈ Ici (0 : ℝ) := Real.sqrt_nonneg _
  exact (hpoint d W hW V hV).trans ((hmono hdI hsI hd).trans hsmall.le)

theorem cg_finite_family_scale {k : ℕ} (F : Finset (Vec k → Bool))
    (hf : ∀ f ∈ F, Measurable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ f ∈ F, ∀ d : ℕ, ∀ W ∈ stiefel d k, ∀ V ∈ stiefel d k,
      frob (W-V) ≤ r → cgDisagreement (frameRule f W) (frameRule f V) ≤ ε := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert f F hnot ih =>
    obtain ⟨s, hs, hF⟩ := ih (fun g hg => hf g (Finset.mem_insert_of_mem hg))
    obtain ⟨t, ht, hf'⟩ := cg_fixed_scale f (hf f (Finset.mem_insert_self _ _)) hε
    refine ⟨min s t, lt_min hs ht, ?_⟩
    intro g hg d W hW V hV hd
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hf' d W hW V hV (hd.trans (min_le_right _ _))
    · exact hF g hg d W hW V hV (hd.trans (min_le_left _ _))

/-- A finite alphabet for the feature-space rules lifts to a finite family of
frame-based rules, with a frame count exponential in ambient dimension. -/
theorem cg_projection_family_net {k : ℕ} {F : Set (Vec k → Bool)}
    (T : Finset (Vec k → Bool)) (hT : (↑T : Set _) ⊆ F)
    (hF : ∀ f ∈ F, Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hrule : ∀ f ∈ F, ∃ g ∈ T, cgDisagreement f g ≤ ε/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℕ, ∃ H : Finset (Vec d → Bool),
      (↑H : Set _) ⊆ projClass (k := k) (↑T : Set (Vec k → Bool)) d ∧
      (∀ h ∈ projClass F d, ∃ h' ∈ H, cgDisagreement h h' ≤ ε) ∧
      (H.card : ℝ) ≤ (T.card : ℝ) * C ^ (d*k) := by
  classical
  obtain ⟨ρ, hρ, hscale⟩ := cg_finite_family_scale T
    (fun f hf => hF f (hT hf)) (show 0 < ε/2 by linarith)
  refine ⟨(Real.sqrt k + ρ/2)/(ρ/2), (le_div_iff₀ (by linarith)).mpr (by
    linarith [Real.sqrt_nonneg (k : ℝ)]), ?_⟩
  intro d
  obtain ⟨Wnet, hWnet, hcov, hnum⟩ := cg_stiefel_finite_net d k hρ
  let H := (T ×ˢ Wnet).image (fun (p : (Vec k → Bool) × Matrix (Fin d) (Fin k) ℝ) =>
    frameRule p.1 p.2)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨⟨f,W⟩, hFW, rfl⟩ := Finset.mem_image.mp hh
    have hm := Finset.mem_product.mp hFW
    exact ⟨f,hm.1,W,hWnet hm.2,rfl⟩
  · intro h hh
    obtain ⟨f,hf,W,hW,rfl⟩ := hh
    obtain ⟨g,hg,hfg⟩ := hrule f hf
    obtain ⟨V,hV,hWV⟩ := hcov W hW
    refine ⟨frameRule g V, Finset.mem_image.mpr
      ⟨(g,V), Finset.mem_product.mpr ⟨hg,hV⟩, rfl⟩, ?_⟩
    have h1 := cg_projected_rule_disagreement f g (hF f hf) (hF g (hT hg)) hW
    have h2 := hscale g hg d W hW V (hWnet hV) hWV
    have h3 := cg_disagreement_triangle (frameRule f W) (frameRule g W) (frameRule g V)
    linarith
  · have hh : (H.card : ℝ) ≤ ((T ×ˢ Wnet).card : ℝ) := by exact_mod_cast Finset.card_image_le
    rw [Finset.card_product, Nat.cast_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hnum (by positivity))

end CondGeoVerif

end CGSource46

-- CGDualVariational
section CGSource47


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_inner_integrable {r : ℕ} (a : Vec r) :
    Integrable (fun z : Vec r => ⟪a,z⟫) (gauss r) :=
  (IsGaussian.memLp_dual (gauss r) (innerSL ℝ a) 2 (by finiteness)).integrable (by norm_num)

theorem cg_protocol_mul_clip_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (e f : X → ℝ) (he : Measurable e) (h01 : ∀ x, 0 ≤ e x ∧ e x ≤ 1) (hf : Integrable f μ) :
    Integrable (fun x => e x * f x) μ := by
  refine hf.norm.mono' (he.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [] with x
  rw [norm_mul, Real.norm_eq_abs (e x),abs_of_nonneg (h01 x).1]
  exact mul_le_of_le_one_left (norm_nonneg (f x)) (h01 x).2

theorem cg_protocol_dual_hinge_integrable {r : ℕ} {D : Vec r → Bool} (hD : Measurable D)
    (α : ℝ) (γ : Vec r) :
    Integrable (fun z => max (ind (D z) - α - ⟪γ,z⟫) 0) (gauss r) := by
  have H := cg_bounded_alloc_integrable (cg_ind_measurable.comp hD) (fun z => cg_ind_bounds (D z))
  let L (z : Vec r) := ind (D z)-α-⟪γ,z⟫
  have hL : Integrable L (gauss r) := (H.sub (integrable_const α)).sub (cg_protocol_inner_integrable γ)
  have hm : Measurable L := ((cg_ind_measurable.comp hD).sub_const α).sub (innerSL ℝ γ).continuous.measurable
  refine hL.norm.mono' ((hm.max measurable_const).aestronglyMeasurable) ?_
  filter_upwards [] with x
  change ‖max (L x) 0‖ ≤ ‖L x‖
  by_cases h : 0 ≤ L x
  · rw [max_eq_left h]
  · simp [max_eq_right (le_of_not_ge h)]

noncomputable def cgDualAffine {r : ℕ} (η : ℝ) (D : Vec r → Bool)
    (α : ℝ) (γ : Vec r) (e : Vec r → ℝ) : ℝ :=
  (∫ z, e z * ind (D z) ∂(gauss r)) + α*(η - ∫ z,e z ∂(gauss r)) -
    ∫ z, e z * ⟪γ,z⟫ ∂(gauss r)

theorem cg_protocol_dual_affine_formula {r : ℕ} {D : Vec r → Bool} (hD : Measurable D)
    {e : Vec r → ℝ} (he : Measurable e) (h01 : ∀ x, 0 ≤ e x ∧ e x ≤ 1)
    (η α : ℝ) (γ : Vec r) :
    cgDualAffine η D α γ e = η*α + ∫ z,e z * (ind (D z)-α-⟪γ,z⟫) ∂(gauss r) := by
  have hi := cg_bounded_obj_integrable he h01 hD
  have hE := cg_bounded_alloc_integrable he h01
  have hg := cg_protocol_mul_clip_integrable e (fun z => ⟪γ,z⟫)
    he h01 (cg_protocol_inner_integrable γ)
  have heα : Integrable (fun z => e z * α) (gauss r) := hE.mul_const α
  have H : (fun z => e z * (ind (D z)-α-⟪γ,z⟫)) =
      (fun z => (e z * ind (D z)-e z*α)-e z*⟪γ,z⟫) := by ext z; ring
  unfold cgDualAffine
  rw [H]
  have HD := integral_sub (hi.sub heα) hg
  have HH := integral_sub hi heα
  change (∫ z, (e z*ind (D z) - e z*α)-e z*⟪γ,z⟫ ∂(gauss r)) = _ at HD
  change (∫ z, e z*ind (D z) - e z*α ∂(gauss r)) = _ at HH
  rw [HD]
  change _ = _ + ((∫ z, e z*ind (D z)-e z*α ∂(gauss r)) - ∫ z,e z*⟪γ,z⟫ ∂(gauss r))
  rw [HH,integral_mul_const]
  ring

theorem cg_protocol_dual_variational {r : ℕ} {D : Vec r → Bool} (hD : Measurable D)
    (η α : ℝ) (γ : Vec r) :
    (∀ e : Vec r → ℝ, Measurable e → (∀ z, 0 ≤ e z ∧ e z ≤ 1) →
      cgDualAffine η D α γ e ≤ dualObj η D α γ) ∧
    ∃ e : Vec r → ℝ, Measurable e ∧ (∀ z, 0 ≤ e z ∧ e z ≤ 1) ∧
      cgDualAffine η D α γ e = dualObj η D α γ := by
  let L (z : Vec r) := ind (D z) - α - ⟪γ,z⟫
  have hL : Measurable L :=
    ((cg_ind_measurable.comp hD).sub_const α).sub (innerSL ℝ γ).continuous.measurable
  have hLi : Integrable L (gauss r) :=
    ((cg_bounded_alloc_integrable (cg_ind_measurable.comp hD) (fun z => cg_ind_bounds (D z))).sub
      (integrable_const α)).sub (cg_protocol_inner_integrable γ)
  constructor
  · intro e he h01
    rw [cg_protocol_dual_affine_formula hD he h01]
    unfold dualObj
    apply add_le_add_right
    exact integral_mono (cg_protocol_mul_clip_integrable e L he h01 hLi)
      (cg_protocol_dual_hinge_integrable hD α γ) (fun z => by
        change e z * L z ≤ max (L z) 0
        by_cases h : 0 ≤ L z
        · rw [max_eq_left h]
          exact mul_le_of_le_one_left h (h01 z).2
        · rw [max_eq_right (le_of_not_ge h)]
          exact mul_nonpos_of_nonneg_of_nonpos (h01 z).1 (le_of_not_ge h))
  · let e := {z | 0 ≤ L z}.indicator (fun _ => (1:ℝ))
    have he : Measurable e := measurable_const.indicator (measurableSet_le measurable_const hL)
    have h01 (z) : 0 ≤ e z ∧ e z ≤ 1 := by
      classical
      by_cases h : 0 ≤ L z <;> simp [e,h]
    refine ⟨e,he,h01,?_⟩
    rw [cg_protocol_dual_affine_formula hD he h01]
    unfold dualObj
    congr 1
    apply integral_congr_ae
    filter_upwards [] with z
    change e z * L z = max (L z) 0
    by_cases h : 0 ≤ L z <;> simp [e,h,max_eq_left, max_eq_right, le_of_not_ge]

theorem cg_protocol_feasible_inner_zero {r : ℕ} {η : ℝ} {e : Vec r → ℝ}
    (he : e ∈ errorAllocs 1 η r) (γ : Vec r) :
    (∫ z, e z * ⟪γ,z⟫ ∂(gauss r)) = 0 := by
  have hform (z : Vec r) : e z * ⟪γ,z⟫ = ∑ i, γ i * (z i * e z) := by
    simp only [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hi (i : Fin r) : Integrable (fun z : Vec r => γ i * (z i * e z)) (gauss r) := by
    let L : StrongDual ℝ (Vec r) := PiLp.proj 2 (fun _ : Fin r => ℝ) i
    have H := (IsGaussian.memLp_dual (gauss r) L 2 (by finiteness)).integrable (by norm_num)
    have HH : Integrable (fun z : Vec r => e z * z i) (gauss r) :=
      cg_protocol_mul_clip_integrable e (fun z => L z) he.1 he.2.1 H
    simpa only [mul_comm (e _) (_ : ℝ)] using HH.const_mul (γ i)
  simp_rw [hform]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul,fun i => he.2.2.2 rfl i]
  simp

theorem cg_protocol_weak_duality {r : ℕ} {η : ℝ} {D : Vec r → Bool} (hD : Measurable D)
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (α : ℝ) (γ : Vec r) :
    Mprog 1 η D ≤ dualObj η D α γ := by
  have hne := Set.Nonempty.image (cgObj D) (show (errorAllocs 1 η r).Nonempty from
    ⟨_,cg_const_alloc 1 h0 h1⟩)
  change sSup (cgObj D '' errorAllocs 1 η r) ≤ _
  apply csSup_le hne
  rintro _ ⟨e,he,rfl⟩
  have H := (cg_protocol_dual_variational hD η α γ).1 e he.1 he.2.1
  unfold cgDualAffine at H
  rw [he.2.2.1,cg_protocol_feasible_inner_zero he γ,sub_self,mul_zero,add_zero,sub_zero] at H
  exact H

end CondGeoVerif
end CGSource47

-- CGLiftRisk
section CGSource48

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_err_as_base {d m k : ℕ} (f : Vec k → Bool)
    (P : Matrix (Fin d) (Fin m) ℝ) (p : Vec d × Bool) :
    errInd f P p = ind (decide (frameRule f (P * coordFrame m k) p.1 ≠ p.2)) := by
  unfold errInd anchorCoords revealed frameRule
  rw [Matrix.transpose_mul,cg_matVec_mul]
  simp [ne_comm]

theorem cg_protocol_disagree_measurable {m k r : ℕ} {f g : Vec k → Bool}
    (hf : Measurable f) (hg : Measurable g)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ) :
    Measurable (fun p : Vec m × Vec r => condDisagree f g C R p.1 p.2) := by
  have H := hg.comp (((cg_matVec_continuous Cᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous Rᵀ).measurable.comp measurable_snd))
  have J := hf.comp (((cg_matVec_continuous (coordFrame m k)ᵀ).measurable).comp
      (measurable_fst : Measurable (Prod.fst : Vec m × Vec r → Vec m)))
  change Measurable (fun p : Vec m × Vec r =>
    decide (g (matVec Cᵀ p.1 + matVec Rᵀ p.2) ≠ f (matVec (coordFrame m k)ᵀ p.1)))
  have hS : MeasurableSet {p : Vec m × Vec r |
      g (matVec Cᵀ p.1 + matVec Rᵀ p.2) ≠ f (matVec (coordFrame m k)ᵀ p.1)} :=
    (measurableSet_eq_fun H J).compl
  have heq : (fun p : Vec m × Vec r => decide (g (matVec Cᵀ p.1 + matVec Rᵀ p.2) ≠
      f (matVec (coordFrame m k)ᵀ p.1))) = (fun p => if p ∈ {q : Vec m × Vec r |
      g (matVec Cᵀ q.1 + matVec Rᵀ q.2) ≠ f (matVec (coordFrame m k)ᵀ q.1)} then true else false) := by
    funext p
    by_cases h : g (matVec Cᵀ p.1 + matVec Rᵀ p.2) ≠ f (matVec (coordFrame m k)ᵀ p.1) <;> simp [h]
  rw [heq]
  exact Measurable.ite hS measurable_const measurable_const

theorem cg_protocol_lift_risk_integral {d m k r : ℕ} (μ : Measure (Vec d × Bool))
    [IsProbabilityMeasure μ] (P : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin d) (Fin r) ℝ) (hPN : Pᵀ*N=0)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ)
    {f g : Vec k → Bool} (hf : Measurable f) (hg : Measurable g) :
    risk μ (frameRule f (P * coordFrame m k)) - risk μ (frameRule g (P*C+N*R)) =
      (∫ p, (2 * errInd f P p - 1) *
        ind (condDisagree f g C R (revealed P p.1) (matVec Nᵀ (resid P p.1))) ∂μ) := by
  classical
  let a := frameRule f (P * coordFrame m k)
  let b := frameRule g (P*C+N*R)
  have ha : Measurable a := hf.comp (cg_matVec_continuous _).measurable
  have hb : Measurable b := hg.comp (cg_matVec_continuous _).measurable
  let E : Set (Vec d × Bool) := {p | a p.1 ≠ b p.1}
  let T : Set (Vec d × Bool) := {p | a p.1 ≠ p.2}
  have hE : MeasurableSet E := (measurableSet_eq_fun (ha.comp measurable_fst)
      (hb.comp measurable_fst)).compl
  have hT : MeasurableSet T := (measurableSet_eq_fun (ha.comp measurable_fst)
      measurable_snd).compl
  have H (p : Vec d × Bool) :
      (2 * errInd f P p - 1) *
        ind (condDisagree f g C R (revealed P p.1) (matVec Nᵀ (resid P p.1))) =
      (T∩E).indicator (fun _ => (2 : ℝ)) p - E.indicator (fun _ => (1 : ℝ)) p := by
    have H' := cg_protocol_lift_prediction P N hPN C R f g p.1
    change (condDisagree f g C R (revealed P p.1) (matVec Nᵀ (resid P p.1)) = true) ↔ p ∈ E at H'
    rw [cg_protocol_err_as_base]
    change (2 * ind (decide (p ∈ T)) - 1) * _ = _
    by_cases hE' : p ∈ E
    · have hD := H'.mpr hE'
      by_cases hT' : p ∈ T <;> simp [hT',hE',hD,ind]
    · have hD : ¬ condDisagree f g C R (revealed P p.1) (matVec Nᵀ (resid P p.1)) = true :=
        fun h => hE' (H'.mp h)
      have hd : condDisagree f g C R (revealed P p.1) (matVec Nᵀ (resid P p.1)) = false :=
        Bool.eq_false_iff.mpr hD
      simp [hd,ind,hE']
  change risk μ a - risk μ b = _
  rw [cg_risk_disagreement_events μ a b ha hb]
  simp_rw [H]
  rw [integral_sub ((integrable_const 2).indicator (hT.inter hE)) ((integrable_const 1).indicator hE),
    integral_indicator_const 2 (hT.inter hE),integral_indicator_const 1 hE]
  simp [T,E,Measure.real,mul_comm]

end CondGeoVerif

end CGSource48

-- CGPrimalMoments
section CGSource49


open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace CondGeoVerif

abbrev cgMomentBase (r : ℕ) := ℝ × Vec r

noncomputable def cgPrimalFeature {r : ℕ} (i : Fin r) : cgL2 (gauss r) :=
  (IsGaussian.memLp_dual (gauss r) (PiLp.proj 2 (fun _ : Fin r => ℝ) i) 2
    (by finiteness)).toLp (fun z : Vec r => z i)

noncomputable def cgPrimalDisagree {r : ℕ} (D : Vec r → Bool) (hD : Measurable D) :
    cgL2 (gauss r) :=
  (cg_protocol_clip_memLp _ _ (cg_ind_measurable.comp hD) (fun z => cg_ind_bounds (D z))).toLp
    (fun z => ind (D z))

noncomputable def cgPrimalMM {r : ℕ} (D : Vec r → Bool) (hD : Measurable D) :
    cgL2 (gauss r) →ₗ[ℝ] (cgMomentBase r × ℝ) where
  toFun e := ((innerSL ℝ (Lp.const 2 (gauss r) 1) e,
    WithLp.toLp 2 (fun i => innerSL ℝ (cgPrimalFeature i) e)),
    innerSL ℝ (cgPrimalDisagree D hD) e)
  map_add' e g := by
    refine Prod.ext (Prod.ext (by simp [inner_add_right]) ?_) (by simp [inner_add_right])
    ext i
    change innerSL ℝ (cgPrimalFeature i) (e+g) = _ + _
    exact map_add _ _ _
  map_smul' c e := by
    refine Prod.ext (Prod.ext (by simp) ?_) (by simp)
    ext i
    change innerSL ℝ (cgPrimalFeature i) (c • e) = c • _
    exact map_smul _ _ _

noncomputable def cgPrimalValues {r : ℕ} (D : Vec r → Bool) (e : Vec r → ℝ) : cgMomentBase r × ℝ :=
  ((∫ z, e z ∂(gauss r),WithLp.toLp 2 fun i => ∫ z, z i * e z ∂(gauss r)),
    ∫ z,e z * ind (D z) ∂(gauss r))

theorem cg_protocol_inner_L2_represent {X : Type*} [MeasurableSpace X] {P : Measure X}
    (a b : cgL2 P) {f g : X → ℝ} (hf : a =ᵐ[P] f) (hg : b =ᵐ[P] g) :
    innerSL ℝ a b = ∫ x, f x*g x ∂P := by
  rw [innerSL_apply_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

theorem cg_protocol_primal_MM_rep {r : ℕ} {D : Vec r → Bool} (hD : Measurable D)
    (u : cgL2 (gauss r)) {e : Vec r → ℝ} (he : u =ᵐ[gauss r] e) :
    cgPrimalMM D hD u = cgPrimalValues D e := by
  have HC := cg_protocol_inner_L2_represent (Lp.const 2 (gauss r) 1) u (Lp.coeFn_const 2 (gauss r) (1:ℝ)) he
  have HD := cg_protocol_inner_L2_represent (cgPrimalDisagree D hD) u
    (MemLp.coeFn_toLp (cg_protocol_clip_memLp _ _ (cg_ind_measurable.comp hD) (fun z => cg_ind_bounds (D z)))) he
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simpa [cgPrimalMM,cgPrimalValues] using HC
  · ext i
    have H := cg_protocol_inner_L2_represent (cgPrimalFeature i) u
      (MemLp.coeFn_toLp (IsGaussian.memLp_dual (gauss r) (PiLp.proj 2 (fun _ : Fin r => ℝ) i) 2 (by finiteness))) he
    exact H
  · change innerSL ℝ (cgPrimalDisagree D hD) u = _
    rw [HD]
    change (∫ x, ind (D x) * e x ∂(gauss r)) = ∫ x, e x * ind (D x) ∂(gauss r)
    simp_rw [mul_comm (ind (D _)) (e _)]

theorem cg_protocol_primal_moments_compact {r : ℕ} (D : Vec r → Bool) (hD : Measurable D) :
    IsCompact ((cgPrimalMM D hD) '' cgL2Box (gauss r)) ∧
    Convex ℝ ((cgPrimalMM D hD) '' cgL2Box (gauss r)) := by
  obtain ⟨hc,hs,hb⟩ := cg_protocol_L2Box_compact (gauss r)
  refine ⟨?_,hc.linear_image _⟩
  let G (x : WeakSpace ℝ (cgL2 (gauss r))) := cgPrimalMM D hD ((toWeakSpace ℝ _).symm x)
  have he (f : StrongDual ℝ (cgL2 (gauss r))) :
      Continuous (fun x : WeakSpace ℝ (cgL2 (gauss r)) => f ((toWeakSpace ℝ _).symm x)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ (cgL2 (gauss r))).flip f
  have HG : Continuous G := by
    refine (Continuous.prodMk ?_ (he _))
    refine Continuous.prodMk (he _) ?_
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi (fun i => he (innerSL ℝ (cgPrimalFeature i)))
  have HH := (cg_protocol_weak_hilbert_compact hc hs hb).image HG
  rw [Set.image_image] at HH
  exact HH

theorem cg_protocol_primal_moments_range {r : ℕ} {D : Vec r → Bool} (hD : Measurable D)
    (p : cgMomentBase r × ℝ) :
    p ∈ (cgPrimalMM D hD) '' cgL2Box (gauss r) ↔
      ∃ e : Vec r → ℝ, Measurable e ∧ (∀ z, 0 ≤ e z ∧ e z ≤ 1) ∧ cgPrimalValues D e = p := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨e,he,h01,hr⟩ := cg_protocol_L2Box_repr _ u hu
    exact ⟨e,he,h01,(cg_protocol_primal_MM_rep hD u hr).symm⟩
  · rintro ⟨e,he,h01,rfl⟩
    let h := cg_protocol_clip_memLp (gauss r) e he h01
    exact ⟨h.toLp e,cg_protocol_L2Box_toLp _ he h01,
      cg_protocol_primal_MM_rep hD _ (MemLp.coeFn_toLp h)⟩

end CondGeoVerif
end CGSource49

-- CGPrimalAttain
section CGSource50


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_primal_feasible_fiber {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (t : ℝ) :
    (((η,0),t) : cgMomentBase r × ℝ) ∈ (cgPrimalMM D hD) '' cgL2Box (gauss r) ↔
      ∃ e ∈ errorAllocs 1 η r, (∫ z, e z * ind (D z) ∂(gauss r)) = t := by
  rw [cg_protocol_primal_moments_range hD]
  constructor
  · rintro ⟨e,he,h01,h⟩
    refine ⟨e,⟨he,h01,?_⟩,congrArg Prod.snd h⟩
    refine ⟨congrArg (fun z : cgMomentBase r × ℝ => z.1.1) h,fun _ i => ?_⟩
    exact congrArg (fun z : cgMomentBase r × ℝ => z.1.2 i) h
  · rintro ⟨e,h,t_eq⟩
    refine ⟨e,h.1,h.2.1,Prod.ext (Prod.ext h.2.2.1 ?_) t_eq⟩
    ext i
    exact h.2.2.2 rfl i

theorem cg_protocol_primal_exact {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∃ e ∈ errorAllocs 1 η r, (∫ z, e z * ind (D z) ∂(gauss r)) = Mprog 1 η D := by
  let S := (cgPrimalMM D hD) '' cgL2Box (gauss r)
  have hc : IsCompact S := (cg_protocol_primal_moments_compact D hD).1
  let b : cgMomentBase r := (η,0)
  have H : ∃ t, (b,t) ∈ S := ⟨_,(cg_protocol_primal_feasible_fiber hD _).2
    ⟨(fun _ => η),cg_const_alloc 1 h0 h1,rfl⟩⟩
  obtain ⟨t,ht,htmax⟩ := cg_protocol_max_fiber hc b H
  obtain ⟨e,he,het⟩ := (cg_protocol_primal_feasible_fiber hD t).1 ht
  refine ⟨e,he,het.trans ?_⟩
  change t = sSup (cgObj D '' errorAllocs 1 η r)
  apply le_antisymm
  · exact le_csSup (cg_Mprog_bdd 1 η hD) ⟨e,he,het⟩
  · refine csSup_le ⟨t,⟨e,he,het⟩⟩ ?_
    rintro y ⟨z,hz,rfl⟩
    exact htmax _ ((cg_protocol_primal_feasible_fiber hD _).2 ⟨z,hz,rfl⟩)

theorem cg_protocol_affine_gauss_moment {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (h01 : ∀ z, 0 ≤ e z ∧ e z ≤ 1) (γ : Vec r) :
    (∫ z, e z * ⟪γ,z⟫ ∂(gauss r)) =
      ⟪γ, (WithLp.toLp 2 fun i : Fin r => ∫ z,z i*e z ∂(gauss r) : Vec r)⟫ := by
  have H (z : Vec r) : e z * ⟪γ,z⟫ = ∑ i, γ i*(z i*e z) := by
    simp only [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hi (i : Fin r) : Integrable (fun z : Vec r => γ i*(z i*e z)) (gauss r) := by
    let L : StrongDual ℝ (Vec r) := PiLp.proj 2 (fun _ : Fin r => ℝ) i
    have H := (IsGaussian.memLp_dual (gauss r) L 2 (by finiteness)).integrable (by norm_num)
    have HH : Integrable (fun z : Vec r => e z * z i) (gauss r) :=
      cg_protocol_mul_clip_integrable e (fun z => L z) he h01 H
    simpa only [mul_comm (e _) (_ : ℝ)] using HH.const_mul (γ i)
  simp_rw [H]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp [integral_const_mul,PiLp.inner_apply,Real.inner_apply,mul_comm]

set_option maxHeartbeats 850000 in
theorem cg_protocol_approx_dual_gap {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 ≤ η) (h1 : η ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : ℝ) (γ : Vec r), dualObj η D α γ ≤ Mprog 1 η D + ε := by
  let S := (cgPrimalMM D hD) '' cgL2Box (gauss r)
  let b : cgMomentBase r := (η,0)
  obtain ⟨hc,hconv⟩ := cg_protocol_primal_moments_compact D hD
  obtain ⟨e,he,hm⟩ := cg_protocol_primal_exact hD h0 h1
  have hb : (b,Mprog 1 η D) ∈ S := (cg_protocol_primal_feasible_fiber hD _).2 ⟨e,he,hm⟩
  have hmax (t : ℝ) (ht : (b,t) ∈ S) : t ≤ Mprog 1 η D := by
    obtain ⟨u,hu,hrt⟩ := (cg_protocol_primal_feasible_fiber hD t).1 ht
    exact le_csSup (cg_Mprog_bdd 1 η hD) ⟨u,hu,hrt⟩
  obtain ⟨F,hF⟩ := cg_protocol_approx_fiber_support hc.isClosed hconv b hb hmax hε
  let a := F (1,0)
  let L : StrongDual ℝ (Vec r) := F.comp (ContinuousLinearMap.inr ℝ ℝ (Vec r))
  let v := (InnerProductSpace.toDual ℝ (Vec r)).symm L
  let α := -a
  let γ := -v
  refine ⟨α,γ,?_⟩
  obtain ⟨p,hp,hp01,hpd⟩ := (cg_protocol_dual_variational hD η α γ).2
  have hpS : cgPrimalValues D p ∈ S := (cg_protocol_primal_moments_range hD _).2 ⟨p,hp,hp01,rfl⟩
  have H := hF _ hpS
  have hx (x : cgMomentBase r) : F x = x.1*a + ⟪v,x.2⟫ := by
    have H : x = x.1 • (1,0) + (0,x.2) := by ext <;> simp
    conv_lhs => rw [H,map_add,map_smul]
    have Hv : ⟪v,x.2⟫ = L x.2 := InnerProductSpace.toDual_symm_apply
    change x.1*F (1,0) + F (0,x.2) = _
    rw [Hv]
    simp [a,L]
  rw [hx] at H
  simp only [cgPrimalValues,b,Prod.fst_sub,Prod.snd_sub,sub_zero] at H
  rw [← cg_protocol_affine_gauss_moment hp hp01 v] at H
  rw [← hpd]
  unfold cgDualAffine α γ
  simp_rw [inner_neg_left,mul_neg,integral_neg]
  linarith

end CondGeoVerif
end CGSource50

-- CGGaussianHalfMoments
section CGSource51


open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace CondGeoVerif

theorem cg_protocol_gauss_real_half (v : ℝ≥0) :
    (1:ℝ)/2 ≤ (gaussianReal 0 v).real (Iic 0) := by
  let Q := gaussianReal 0 v
  have H : Q.map (fun x => -x) = Q := by
    simpa [Q] using (gaussianReal_map_neg (μ:=0) (v:=v))
  have E : (fun x : ℝ => -x) ⁻¹' Iic 0 = Ici 0 := by
    ext x; simp [Set.mem_Iic,Set.mem_Ici,neg_nonpos]
  have HE : Q.real (Iic 0) = Q.real (Ici 0) := by
    unfold Measure.real
    calc
      _ = ((Q.map (fun x : ℝ => -x)) (Iic 0)).toReal := congrArg (fun m : Measure ℝ => (m (Iic 0)).toReal) H.symm
      _ = _ := by rw [Measure.map_apply measurable_neg measurableSet_Iic,E]
  have HU : Iic (0:ℝ) ∪ Ici 0 = univ := by ext x; simp [le_total x 0]
  have H1 := measureReal_union_le (μ:=Q) (Iic 0) (Ici 0)
  rw [HU,show Q.real univ = 1 by simp,← HE] at H1
  change 1/2 ≤ Q.real (Iic 0)
  linarith

theorem cg_protocol_gauss_dual_map {r : ℕ} (γ : Vec r) :
    (gauss r).map (fun z => ⟪γ,z⟫) = gaussianReal 0 (NNReal.mk (‖γ‖^2) (sq_nonneg _)) := by
  let L : StrongDual ℝ (Vec r) := innerSL ℝ γ
  have H := IsGaussian.map_eq_gaussianReal (μ := gauss r) L
  rw [integral_strongDual_stdGaussian,variance_dual_stdGaussian,innerSL_apply_norm] at H
  have HL : (fun z : Vec r => ⟪γ,z⟫) = (L : Vec r → ℝ) := by
    funext z
    simp [L,innerSL_apply_apply]
  rw [HL]
  simpa only [Real.toNNReal_of_nonneg (sq_nonneg ‖γ‖)] using H

theorem cg_protocol_gauss_half {r : ℕ} (γ : Vec r) :
    (1:ℝ)/2 ≤ (gauss r).real {z | ⟪γ,z⟫ ≤ 0} := by
  have H := cg_protocol_gauss_real_half (NNReal.mk (‖γ‖^2) (sq_nonneg _))
  rw [← cg_protocol_gauss_dual_map γ] at H
  unfold Measure.real at H ⊢
  have hm : Measurable (fun z : Vec r => ⟪γ,z⟫) := (innerSL ℝ γ).continuous.measurable
  rw [Measure.map_apply hm measurableSet_Iic] at H
  exact H

theorem cg_protocol_gaussian_exp_first_integral :
    (∫ x in Ioi (0:ℝ), x * Real.exp (-(x^2/2))) = 1 := by
  have H := integral_mul_cexp_neg_mul_sq (b := ((1:ℂ)/2)) (by norm_num)
  have he (x : ℝ) : ((x * Real.exp (-(x^2/2)) : ℝ) : ℂ) =
      (x:ℂ) * Complex.exp (-((1:ℂ)/2)*(x:ℂ)^2) := by
    push_cast
    congr 2
    ring
  have HC : ((∫ x in Ioi (0:ℝ), x * Real.exp (-(x^2/2)) : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal (μ := volume.restrict (Ioi (0:ℝ))) (f := fun x => x * Real.exp (-(x^2/2)))]
    simp_rw [he]
    simpa using H
  exact_mod_cast HC

theorem cg_protocol_gauss_unit_pos :
    (∫ x, max x 0 ∂(gaussianReal 0 1)) = (Real.sqrt (2*Real.pi))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  have H : (fun x => gaussianPDFReal 0 1 x • max x 0) =
      (Ioi (0:ℝ)).indicator (fun x => (Real.sqrt (2*Real.pi))⁻¹ * (x * Real.exp (-(x^2/2)))) := by
    ext x
    by_cases h : 0 < x
    · simp [Set.indicator_of_mem, h, gaussianPDFReal_def, max_eq_left h.le,smul_eq_mul]
      ring
    · simp [h,Set.indicator_of_notMem,max_eq_right (le_of_not_gt h),smul_eq_mul]
  rw [H,integral_indicator measurableSet_Ioi,integral_const_mul,cg_protocol_gaussian_exp_first_integral,mul_one]

theorem cg_protocol_gauss_dual_pos {r : ℕ} (γ : Vec r) :
    (∫ x, max (⟪γ,x⟫) 0 ∂(gauss r)) = ‖γ‖ / Real.sqrt (2*Real.pi) := by
  have hm : Measurable (fun z : Vec r => ⟪γ,z⟫) := (innerSL ℝ γ).continuous.measurable
  rw [← integral_map (f:=fun a : ℝ => max a 0) hm.aemeasurable
    ((measurable_id.max measurable_const).aestronglyMeasurable),cg_protocol_gauss_dual_map]
  have H := gaussianReal_map_const_mul (μ:=0) (v:=1) ‖γ‖
  rw [mul_zero,mul_one] at H
  rw [← H,integral_map (f:=fun a : ℝ => max a 0) (by fun_prop)
    ((measurable_id.max measurable_const).aestronglyMeasurable)]
  have E (x : ℝ) : max (‖γ‖ * x) 0 = ‖γ‖ * max x 0 := by
    by_cases h : 0 ≤ x
    · rw [max_eq_left h,max_eq_left (mul_nonneg (norm_nonneg _) h)]
    · rw [max_eq_right (le_of_not_ge h),max_eq_right (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (le_of_not_ge h)),mul_zero]
  simp_rw [E,integral_const_mul,cg_protocol_gauss_unit_pos,div_eq_mul_inv]

end CondGeoVerif
end CGSource51

-- CGDualCompactBounds
section CGSource52


open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_dual_one_zero {r : ℕ} (η : ℝ) (D : Vec r → Bool) :
    dualObj η D 1 0 = η := by
  unfold dualObj
  have H (z : Vec r) : max (ind (D z)-1-⟪(0:Vec r),z⟫) 0 = 0 := by
    rw [inner_zero_left,sub_zero,max_eq_right]
    exact sub_nonpos.mpr (cg_ind_bounds _).2
  simp_rw [H,integral_zero,mul_one,add_zero]

set_option maxHeartbeats 850000 in
theorem cg_protocol_dual_alpha_clamp {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (hη : η < 1 / 2) {α : ℝ} (ha : α < 0) (γ : Vec r) :
    dualObj η D 0 γ < dualObj η D α γ := by
  let S : Set (Vec r) := {z | ⟪γ,z⟫ ≤ 0}
  have hS : MeasurableSet S := measurableSet_le (innerSL ℝ γ).continuous.measurable measurable_const
  let f (z : Vec r) := max (ind (D z) - 0 - ⟪γ,z⟫) 0
  let g (z : Vec r) := max (ind (D z) - α - ⟪γ,z⟫) 0
  let e := S.indicator (fun _ => -α)
  have he : Integrable e (gauss r) := (integrable_const _).indicator hS
  have hf : Integrable f (gauss r) := cg_protocol_dual_hinge_integrable hD 0 γ
  have hg : Integrable g (gauss r) := cg_protocol_dual_hinge_integrable hD α γ
  have H : (∫ z, f z+e z ∂(gauss r)) ≤ ∫ z,g z ∂(gauss r) := by
    apply integral_mono (hf.add he) hg
    intro z
    change f z+e z ≤ g z
    by_cases hz : z ∈ S
    · have hsmall : ⟪γ,z⟫ ≤ 0 := hz
      have hb := (cg_ind_bounds (D z)).1
      rw [show e z = -α from indicator_of_mem hz _]
      dsimp [f,g]
      rw [max_eq_left (by linarith),max_eq_left (by linarith)]
      linarith
    · rw [show e z = 0 from indicator_of_notMem hz _,add_zero]
      change max (ind (D z)-0-⟪γ,z⟫) 0 ≤ max (ind (D z)-α-⟪γ,z⟫) 0
      exact max_le_max_right 0 (by linarith)
  have E : (∫ z,e z ∂(gauss r)) = (-α)*(gauss r).real S := by
    unfold e
    rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_comm]
  rw [integral_add hf he,E] at H
  have HH := mul_le_mul_of_nonneg_left (cg_protocol_gauss_half γ) (show 0 ≤ -α by linarith)
  have Hpos : 0 < (-α)*(1/2-η) := mul_pos (by linarith) (by linarith)
  change η*0 + (∫ z,f z ∂(gauss r)) < η*α + (∫ z,g z ∂(gauss r))
  change (-α)*(1/2) ≤ (-α)*(gauss r).real S at HH
  nlinarith only [H,HH,Hpos]

theorem cg_protocol_dual_large_alpha {r : ℕ} {η α : ℝ} (h0 : 0 < η) (hα : 1 < α)
    (D : Vec r → Bool) (γ : Vec r) : dualObj η D 1 0 < dualObj η D α γ := by
  rw [cg_protocol_dual_one_zero]
  unfold dualObj
  have H : (0:ℝ) ≤ ∫ z, max (ind (D z)-α-⟪γ,z⟫) 0 ∂(gauss r) := integral_nonneg (fun _ => le_max_right _ _)
  nlinarith [mul_pos h0 (sub_pos.mpr hα)]

theorem cg_protocol_dual_norm_lower {r : ℕ} {η α : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (hα : 0 ≤ α) (γ : Vec r) :
    ‖γ‖ / Real.sqrt (2*Real.pi) - α + η*α ≤ dualObj η D α γ := by
  let f (z : Vec r) := max ⟪-γ,z⟫ 0
  have hf : Integrable f (gauss r) := by
    have H := cg_protocol_dual_hinge_integrable (D := fun _ => false) measurable_const 0 γ
    simpa [f,ind,inner_neg_left] using H
  have H := integral_mono (hf.sub (integrable_const α)) (cg_protocol_dual_hinge_integrable hD α γ)
    (fun z => by
      change f z - α ≤ max (ind (D z)-α-⟪γ,z⟫) 0
      by_cases h : 0 ≤ ⟪-γ,z⟫
      · change max ⟪-γ,z⟫ 0 - α ≤ _
        rw [max_eq_left h,inner_neg_left]
        exact (by linarith [(cg_ind_bounds (D z)).1] : -⟪γ,z⟫-α ≤ ind (D z)-α-⟪γ,z⟫).trans (le_max_left _ _)
      · change max ⟪-γ,z⟫ 0 - α ≤ _
        rw [max_eq_right (le_of_not_ge h)]
        exact (by linarith : 0-α ≤ (0:ℝ)).trans (le_max_right _ _))
  have HI : (∫ z, f z-α ∂(gauss r)) = ‖γ‖ / Real.sqrt (2*Real.pi) - α := by
    have HH := integral_sub hf (integrable_const (μ := gauss r) α)
    change (∫ z, f z-α ∂(gauss r)) = _ at HH
    rw [HH,show (∫ z,f z ∂(gauss r)) = ‖-γ‖ / Real.sqrt (2*Real.pi) from cg_protocol_gauss_dual_pos (-γ)]
    simp
  change (∫ z, f z-α ∂(gauss r)) ≤ _ at H
  rw [HI] at H
  unfold dualObj
  linarith

theorem cg_protocol_dual_norm_bound {r : ℕ} {η α : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 ≤ η) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (γ : Vec r)
    (hq : dualObj η D α γ ≤ η) :
    ‖γ‖ ≤ Real.sqrt (2*Real.pi) * (1+η) := by
  have H := cg_protocol_dual_norm_lower (η:=η) hD hα0 γ
  have hP : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [mul_comm]
  exact (div_le_iff₀ hP).mp (by linarith [mul_nonneg h0 hα0])

theorem cg_protocol_dual_bound_lt_four {η : ℝ} (hη : η < 1/2) :
    Real.sqrt (2*Real.pi)*(1+η) < 4 := by
  have H : Real.sqrt (2*Real.pi) < 8/3 := (Real.sqrt_lt' (by norm_num)).mpr
    (by linarith [Real.pi_lt_d2])
  calc
    _ < Real.sqrt (2*Real.pi)*(3/2) :=
      mul_lt_mul_of_pos_left (by linarith) (Real.sqrt_pos.mpr (by positivity))
    _ < 4 := by linarith

theorem cg_protocol_dual_min_bounds {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 < η) (h1 : η < 1/2) (α : ℝ) (γ : Vec r)
    (hmin : IsDualMin η D α γ) :
    0 ≤ α ∧ α ≤ 1 ∧ ‖γ‖ ≤ Real.sqrt (2*Real.pi)*(1+η) := by
  have hq := hmin 1 0
  rw [cg_protocol_dual_one_zero] at hq
  have hA : 0 ≤ α := le_of_not_gt (fun h => (not_lt_of_ge (hmin 0 γ))
    (cg_protocol_dual_alpha_clamp hD h1 h γ))
  have hB : α ≤ 1 := le_of_not_gt (fun h => (not_lt_of_ge (hmin 1 0))
    (cg_protocol_dual_large_alpha h0 h D γ))
  exact ⟨hA,hB,cg_protocol_dual_norm_bound hD h0.le hA hB γ hq⟩

noncomputable def cgDualCompact (r : ℕ) : Set (ℝ × Vec r) :=
  Icc 0 1 ×ˢ closedBall 0 4

theorem cg_protocol_dual_compact_dominates {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 < η) (h1 : η < 1/2) (α : ℝ) (γ : Vec r) :
    ∃ p ∈ cgDualCompact r, dualObj η D p.1 p.2 ≤ dualObj η D α γ := by
  have hbase : ((1:ℝ),(0:Vec r)) ∈ cgDualCompact r := ⟨⟨by norm_num,le_rfl⟩,by simp⟩
  by_cases hn : η ≤ dualObj η D α γ
  · exact ⟨(1,0),hbase,(cg_protocol_dual_one_zero η D).le.trans hn⟩
  have hB : α ≤ 1 := by
    by_contra! h
    exact hn ((cg_protocol_dual_one_zero η D).ge.trans (cg_protocol_dual_large_alpha h0 h D γ).le)
  let a := max α 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have ha1 : a ≤ 1 := max_le hB zero_le_one
  have hq : dualObj η D a γ ≤ dualObj η D α γ := by
    by_cases h : 0 ≤ α
    · rw [show a = α from max_eq_left h]
    · rw [show a = 0 from max_eq_right (le_of_not_ge h)]
      exact (cg_protocol_dual_alpha_clamp hD h1 (lt_of_not_ge h) γ).le
  have hc : ‖γ‖ ≤ 4 := (cg_protocol_dual_norm_bound hD h0.le ha0 ha1 γ
    (hq.trans (le_of_not_ge hn))).trans (cg_protocol_dual_bound_lt_four h1).le
  exact ⟨(a,γ),⟨⟨ha0,ha1⟩,by simpa using hc⟩,hq⟩

end CondGeoVerif
end CGSource52

-- CGLiftDualEval
section CGSource53

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

noncomputable def cgLiftPair {d m r : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin d) (Fin r) ℝ) (p : Vec d × Bool) : Vec m × Vec r :=
  (revealed P p.1,matVec Nᵀ (resid P p.1))

theorem cg_protocol_lift_pair_measurable {d m r : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin d) (Fin r) ℝ) : Measurable (cgLiftPair P N) := by
  unfold cgLiftPair revealed resid
  exact ((cg_matVec_continuous Pᵀ).measurable.comp measurable_fst).prodMk
    ((cg_matVec_continuous Nᵀ).measurable.comp (measurable_fst.sub
      ((cg_matVec_continuous P).measurable.comp
        ((cg_matVec_continuous Pᵀ).measurable.comp measurable_fst))))

theorem cg_protocol_lift_pair_map {d m r : ℕ} (μ : Measure (Vec d × Bool))
    (hμ : GaussMarginal μ) (P : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin d) (Fin r) ℝ) (hP : P ∈ stiefel d m)
    (hN : N ∈ stiefel d r) (hPN : Pᵀ*N=0) :
    μ.map (cgLiftPair P N) = (gauss m).prod (gauss r) := by
  let F (x : Vec d) := (revealed P x,matVec Nᵀ (resid P x))
  have hF : Measurable F := by
    unfold F revealed resid
    exact (cg_matVec_continuous Pᵀ).measurable.prodMk
      ((cg_matVec_continuous Nᵀ).measurable.comp (measurable_id.sub
        ((cg_matVec_continuous P).measurable.comp (cg_matVec_continuous Pᵀ).measurable)))
  change μ.map (F ∘ Prod.fst) = _
  rw [← Measure.map_map hF measurable_fst,show μ.map Prod.fst = gauss d from hμ]
  exact cg_protocol_ortho_gauss_pair P N hP hN hPN

theorem cg_protocol_bounded_inner_measurable {m r : ℕ} {γ : Vec m → Vec r}
    (hγ : Measurable γ) : Measurable (fun p : Vec m × Vec r => ⟪γ p.1,p.2⟫) := by
  exact (continuous_inner : Continuous fun p : Vec r × Vec r => ⟪p.1,p.2⟫).measurable.comp
    ((hγ.comp measurable_fst).prodMk measurable_snd)

theorem cg_protocol_bounded_inner_prod_integrable {m r : ℕ} {γ : Vec m → Vec r}
    (hγ : Measurable γ) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ u, ‖γ u‖ ≤ B) :
    Integrable (fun p : Vec m × Vec r => ⟪γ p.1,p.2⟫) ((gauss m).prod (gauss r)) := by
  have H : Integrable (fun z : Vec r => ‖z‖) (gauss r) := (IsGaussian.integrable_id (μ:=gauss r)).norm
  have H' : Integrable (fun p : Vec m × Vec r => B * ‖p.2‖) ((gauss m).prod (gauss r)) :=
    Integrable.const_mul (μ := (gauss m).prod (gauss r)) (H.comp_snd (gauss m)) B
  apply H'.mono' (cg_protocol_bounded_inner_measurable hγ).aestronglyMeasurable
  filter_upwards [] with p
  exact (norm_inner_le_norm (γ p.1) p.2).trans (mul_le_mul_of_nonneg_right (hbound p.1) (norm_nonneg _))

theorem cg_protocol_dual_hinge_eval {m r : ℕ} (η : ℝ)
    (D : Vec m × Vec r → Bool) (hD : Measurable D)
    (α : Vec m → ℝ) (γ : Vec m → Vec r) (hα : Measurable α) (hγ : Measurable γ)
    (hαB : ∀ u, 0 ≤ α u ∧ α u ≤ 1) (hγB : ∀ u, ‖γ u‖ ≤ 4)
    (hdual : ∀ u, dualObj η (fun z => D (u,z)) (α u) (γ u) =
      Mprog 1 η (fun z => D (u,z))) :
    Integrable (fun p => 2 * (η * α p.1 + max (ind (D p) - α p.1 - ⟪γ p.1,p.2⟫) 0) - ind (D p))
      ((gauss m).prod (gauss r)) ∧
    (∫ p, (2 * (η * α p.1 + max (ind (D p) - α p.1 - ⟪γ p.1,p.2⟫) 0) - ind (D p))
      ∂((gauss m).prod (gauss r))) =
      ∫ u, (2 * Mprog 1 η (fun z => D (u,z)) - (gauss r {z | D (u,z) = true}).toReal) ∂(gauss m) := by
  let M := (gauss m).prod (gauss r)
  have hαm := hα.comp (measurable_fst : Measurable (Prod.fst : Vec m × Vec r → Vec m))
  have hI : Integrable (fun p => ind (D p)) M := by
    apply Integrable.of_bound (cg_ind_measurable.comp hD).aestronglyMeasurable 1
    filter_upwards [] with p
    change ‖ind (D p)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (cg_ind_bounds _).1]
    exact (cg_ind_bounds _).2
  have hA : Integrable (fun p => α p.1) M := by
    apply Integrable.of_bound hαm.aestronglyMeasurable 1
    filter_upwards [] with p
    change ‖α p.1‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (hαB _).1]
    exact (hαB _).2
  have hB := cg_protocol_bounded_inner_prod_integrable hγ (by norm_num : (0:ℝ) ≤ 4) hγB
  let L (p : Vec m × Vec r) := ind (D p)-α p.1-⟪γ p.1,p.2⟫
  have hL : Integrable L M := (hI.sub hA).sub hB
  have hLm : Measurable L := ((cg_ind_measurable.comp hD).sub hαm).sub
    (cg_protocol_bounded_inner_measurable hγ)
  have hH : Integrable (fun p => max (L p) 0) M := by
    apply hL.norm.mono' (hLm.max measurable_const).aestronglyMeasurable
    filter_upwards [] with p
    by_cases h : 0 ≤ L p
    · rw [max_eq_left h]
    · simp [max_eq_right (le_of_not_ge h)]
  let F (p : Vec m × Vec r) := 2 * (η * α p.1 + max (L p) 0) - ind (D p)
  have hF : Integrable F M := (((hA.const_mul η).add hH).const_mul 2).sub hI
  refine ⟨hF,?_⟩
  change (∫ p,F p ∂M) = _
  rw [integral_prod F hF]
  apply integral_congr_ae
  filter_upwards [] with u
  have hDu : Measurable (fun z => D (u,z)) := hD.comp (measurable_const.prodMk measurable_id)
  have hDuI := cg_bounded_alloc_integrable (cg_ind_measurable.comp hDu)
    (fun z => cg_ind_bounds (D (u,z)))
  have hUH := cg_protocol_dual_hinge_integrable hDu (α u) (γ u)
  have hU (z : Vec r) : L (u,z) = ind (D (u,z))-α u-⟪γ u,z⟫ := rfl
  change (∫ z, 2 * (η * α u + max (L (u,z)) 0) - ind (D (u,z)) ∂gauss r) = _
  simp_rw [hU]
  let J (z : Vec r) := max (ind (D (u,z)) - α u - ⟪γ u,z⟫) 0
  have E := integral_sub (((integrable_const (η * α u)).add hUH).const_mul 2) hDuI
  change (∫ z, 2 * (η * α u + J z) - ind (D (u,z)) ∂gauss r) =
    (∫ z, 2 * (η * α u + J z) ∂gauss r) - (∫ z, ind (D (u,z)) ∂gauss r) at E
  rw [E,integral_const_mul]
  have E' := integral_add (integrable_const (η * α u)) hUH
  change (∫ z, (η * α u + J z) ∂gauss r) =
    (∫ _ : Vec r, η * α u ∂gauss r) + (∫ z, J z ∂gauss r) at E'
  rw [E']
  have hdi : (fun z => ind (D (u,z))) = ({z | D (u,z) = true} : Set (Vec r)).indicator
      (fun _ => (1 : ℝ)) := by
    funext z
    cases t : D (u,z) <;> simp [ind,t]
  have hdS : MeasurableSet {z : Vec r | D (u,z) = true} := hDu (measurableSet_singleton true)
  rw [hdi,integral_indicator_const 1 hdS]
  have H := hdual u
  unfold dualObj at H
  simp only [integral_const,probReal_univ,one_smul,smul_eq_mul,one_mul]
  change 2 * (η * α u + ∫ z, J z ∂gauss r) - _ = _
  rw [show (η * α u + ∫ z, J z ∂gauss r) = Mprog 1 η (fun z => D (u,z)) from H]
  simp [Measure.real]

end CondGeoVerif

end CGSource53

-- CGDualMinContinuity
section CGSource54


open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace CondGeoVerif

theorem cg_protocol_dual_compact_isCompact (r : ℕ) : IsCompact (cgDualCompact r) := by
  exact isCompact_Icc.prod (isCompact_closedBall _ _)

theorem cg_protocol_dual_compact_ne (r : ℕ) : (cgDualCompact r).Nonempty :=
  ⟨(0,0),⟨⟨le_rfl,zero_le_one⟩,by simp⟩⟩

set_option maxHeartbeats 850000 in
theorem cg_protocol_dual_continuous_on {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) :
    ContinuousOn (fun p : ℝ × Vec r => dualObj η D p.1 p.2) (cgDualCompact r) := by
  unfold dualObj
  apply (continuous_const.mul continuous_fst).continuousOn.add
  let G (p : ℝ × Vec r) (z : Vec r) := max (ind (D z)-p.1-⟪p.2,z⟫) 0
  change ContinuousOn (fun p => ∫ z,G p z ∂(gauss r)) _
  have gBound : Integrable (fun z : Vec r => 2+4*‖z‖) (gauss r) :=
    (integrable_const (2:ℝ)).add ((IsGaussian.integrable_id (μ:=gauss r)).norm.const_mul (4:ℝ))
  refine continuousOn_of_dominated (F:=G) (bound:=fun z : Vec r => 2+4*‖z‖) ?_ ?_ gBound ?_
  · intro p _
    exact (cg_protocol_dual_hinge_integrable hD p.1 p.2).aestronglyMeasurable
  · rintro p ⟨hp0,hp1⟩
    filter_upwards [] with z
    have H := norm_inner_le_norm (𝕜 := ℝ) p.2 z
    have H' : ‖p.2‖ ≤ 4 := by simpa using hp1
    have H'' : |⟪p.2,z⟫| ≤ 4*‖z‖ := (by simpa only [Real.norm_eq_abs] using H :
      |⟪p.2,z⟫| ≤ ‖p.2‖*‖z‖).trans (mul_le_mul_of_nonneg_right H' (norm_nonneg _))
    have hα : 0 ≤ p.1 := hp0.1
    change ‖max (ind (D z)-p.1-⟪p.2,z⟫) 0‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · linarith only [hα,(cg_ind_bounds (D z)).2,(neg_le_abs _).trans H'']
    · positivity
  · filter_upwards [] with z
    have H : Continuous (fun p : ℝ × Vec r => ⟪p.2,z⟫) :=
      (continuous_id.inner continuous_const).comp continuous_snd
    exact (((continuous_const.sub continuous_fst).sub H).max continuous_const).continuousOn

theorem cg_protocol_exact_dual {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 < η) (h1 : η < 1 / 2) :
    ∃ (α : ℝ) (γ : Vec r), IsDualMin η D α γ ∧ Mprog 1 η D = dualObj η D α γ := by
  obtain ⟨p,hp,hmin⟩ := (cg_protocol_dual_compact_isCompact r).exists_isMinOn
    (cg_protocol_dual_compact_ne r) (cg_protocol_dual_continuous_on hD)
  have H (α : ℝ) (γ : Vec r) : dualObj η D p.1 p.2 ≤ dualObj η D α γ := by
    obtain ⟨q,hq,hval⟩ := cg_protocol_dual_compact_dominates hD h0 h1 α γ
    exact (hmin hq).trans hval
  refine ⟨p.1,p.2,H,le_antisymm (cg_protocol_weak_duality hD h0.le (by linarith) p.1 p.2) ?_⟩
  by_contra! h
  obtain ⟨a,g,ha⟩ := cg_protocol_approx_dual_gap hD h0.le (by linarith)
    (ε := (dualObj η D p.1 p.2 - Mprog 1 η D)/2) (by linarith)
  linarith [H a g]

end CondGeoVerif
end CGSource54

-- CGLiftCertificate
section CGSource55

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_pointwise_lift_ineq {e a b c η : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (2 * e - 1) * c ≤
      (2 * (η * a + max (c-a-b) 0) - c) + 2 * (a*(e-η)) + 2 * (e*b) := by
  have H : e*(c-a-b) ≤ max (c-a-b) 0 := by
    by_cases h : 0 ≤ c-a-b
    · rw [max_eq_left h]
      exact mul_le_of_le_one_left h he1
    · rw [max_eq_right (le_of_not_ge h)]
      exact mul_nonpos_of_nonneg_of_nonpos he0 (le_of_not_ge h)
  linarith only [H]

set_option maxHeartbeats 1400000 in
theorem cg_protocol_lift_cert_with_inner {d m k r : ℕ} (μ : Measure (Vec d × Bool))
    [IsProbabilityMeasure μ] (hμ : GaussMarginal μ)
    (P : Matrix (Fin d) (Fin m) ℝ) (N : Matrix (Fin d) (Fin r) ℝ)
    (hP : P ∈ stiefel d m) (hN : N ∈ stiefel d r) (hPN : Pᵀ*N=0)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ)
    {f g : Vec k → Bool} (hf : Measurable f) (hg : Measurable g)
    {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2)
    (α : Vec m → ℝ) (γ : Vec m → Vec r) (hα : Measurable α) (hγ : Measurable γ)
    (hdual : ∀ u, IsDualMin η (condDisagree f g C R u) (α u) (γ u)) :
    risk μ (frameRule f (P * coordFrame m k)) - risk μ (frameRule g (P*C+N*R)) ≤
      liftEnvelope η f g C R + 2 * scalarStat μ η f P α +
      2 * (∫ p, errInd f P p * ⟪γ (revealed P p.1), matVec Nᵀ (resid P p.1)⟫ ∂μ) := by
  let Q := cgLiftPair P N
  let D (p : Vec m × Vec r) := condDisagree f g C R p.1 p.2
  have hD : Measurable D := cg_protocol_disagree_measurable hf hg C R
  have hQ : Measurable Q := cg_protocol_lift_pair_measurable P N
  have hQlaw : μ.map Q = (gauss m).prod (gauss r) := cg_protocol_lift_pair_map μ hμ P N hP hN hPN
  have hDu (u : Vec m) : Measurable (condDisagree f g C R u) := by
    exact hD.comp (measurable_const.prodMk measurable_id)
  have bd (u : Vec m) := cg_protocol_dual_min_bounds (hDu u) h0 h1 (α u) (γ u) (hdual u)
  have hbα (u : Vec m) : 0 ≤ α u ∧ α u ≤ 1 := ⟨(bd u).1,(bd u).2.1⟩
  have hbγ (u : Vec m) : ‖γ u‖ ≤ 4 :=
    (bd u).2.2.trans (cg_protocol_dual_bound_lt_four h1).le
  have hobj (u : Vec m) :
      dualObj η (fun z => D (u,z)) (α u) (γ u) = Mprog 1 η (fun z => D (u,z)) := by
    obtain ⟨a,b,hm,ho⟩ := cg_protocol_exact_dual (hDu u) h0 h1
    have H := le_antisymm (hdual u a b) (hm (α u) (γ u))
    exact H.trans ho.symm
  obtain ⟨hB,hBeq⟩ := cg_protocol_dual_hinge_eval η D hD α γ hα hγ hbα hbγ hobj
  let B (p : Vec m × Vec r) := 2 * (η * α p.1 + max (ind (D p)-α p.1-⟪γ p.1,p.2⟫) 0) - ind (D p)
  let A (p : Vec d × Bool) := α (revealed P p.1) * (errInd f P p - η)
  let I (p : Vec d × Bool) := errInd f P p * ⟪γ (revealed P p.1),matVec Nᵀ (resid P p.1)⟫
  let E := errInd f P
  have hE : Measurable E := by
    let a := frameRule f (P * coordFrame m k)
    have ha : Measurable a := hf.comp (cg_matVec_continuous _).measurable
    have hp : MeasurableSet {p : Vec d × Bool | a p.1 ≠ p.2} :=
      (measurableSet_eq_fun (ha.comp measurable_fst) measurable_snd).compl
    have H : E = ({p : Vec d × Bool | a p.1 ≠ p.2}).indicator (fun _ => (1:ℝ)) := by
      funext p
      change errInd f P p = _
      rw [cg_protocol_err_as_base]
      change ind (decide (a p.1 ≠ p.2)) = _
      by_cases h : a p.1 ≠ p.2 <;> simp [h,ind]
    rw [H]
    exact measurable_const.indicator hp
  have hEb (p : Vec d × Bool) : 0 ≤ E p ∧ E p ≤ 1 := cg_ind_bounds _
  have hIm : Integrable (fun p : Vec m × Vec r => ⟪γ p.1,p.2⟫) (μ.map Q) := by
    rw [hQlaw]
    exact cg_protocol_bounded_inner_prod_integrable hγ (by norm_num) hbγ
  have hI : Integrable I μ :=
    cg_protocol_mul_clip_integrable E _ hE hEb (hIm.comp_measurable hQ)
  have hBmap : Integrable B (μ.map Q) := hQlaw.symm ▸ hB
  have hBc : Integrable (B ∘ Q) μ := hBmap.comp_measurable hQ
  have hA : Integrable A μ := by
    have hαm := hα.comp (measurable_fst.comp hQ)
    have hAmeas := hαm.mul (hE.sub_const η)
    apply Integrable.of_bound hAmeas.aestronglyMeasurable 2
    filter_upwards [] with p
    change ‖α (Q p).1 * (E p - η)‖ ≤ 2
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hbα _).1,Real.norm_eq_abs]
    have hdiff : |E p - η| ≤ 2 := abs_le.mpr ⟨by linarith [(hEb p).1], by linarith [(hEb p).2]⟩
    exact (mul_le_of_le_one_left (abs_nonneg _) (hbα _).2).trans hdiff
  let L (p : Vec d × Bool) := (2 * E p - 1) * ind (D (Q p))
  have hL : Integrable L μ := by
    have hLmeas : Measurable L :=
      ((hE.const_mul 2).sub_const 1).mul (cg_ind_measurable.comp (hD.comp hQ))
    apply Integrable.of_bound hLmeas.aestronglyMeasurable 1
    filter_upwards [] with p
    change ‖(2 * E p - 1) * ind (D (Q p))‖ ≤ 1
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (cg_ind_bounds _).1]
    have hdiff : |2 * E p - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hEb p).1], by linarith [(hEb p).2]⟩
    exact (mul_le_of_le_one_right (abs_nonneg _) (cg_ind_bounds _).2).trans hdiff
  have H := integral_mono hL ((hBc.add (hA.const_mul 2)).add (hI.const_mul 2))
    (fun p => cg_protocol_pointwise_lift_ineq (hEb p).1 (hEb p).2)
  change (∫ p,L p ∂μ) ≤ (∫ p,(B (Q p) + 2*A p) + 2*I p ∂μ) at H
  have Hsplit1 := integral_add (hBc.add (hA.const_mul 2)) (hI.const_mul 2)
  change (∫ p,(B (Q p) + 2*A p) + 2*I p ∂μ) =
    (∫ p,B (Q p) + 2*A p ∂μ) + ∫ p,2*I p ∂μ at Hsplit1
  have Hsplit2 := integral_add hBc (hA.const_mul 2)
  change (∫ p,B (Q p) + 2*A p ∂μ) =
    (∫ p,B (Q p) ∂μ) + ∫ p,2*A p ∂μ at Hsplit2
  rw [Hsplit1,Hsplit2,integral_const_mul,integral_const_mul] at H
  have hBase : (∫ p,B (Q p) ∂μ) = liftEnvelope η f g C R := by
    rw [← integral_map hQ.aemeasurable hBmap.aestronglyMeasurable,hQlaw]
    exact hBeq
  rw [hBase] at H
  rw [cg_protocol_lift_risk_integral μ P N hPN C R hf hg]
  exact H

end CondGeoVerif

end CGSource55

-- CGLiftMatrix
section CGSource56

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_matrix_cauchy {d r : ℕ} (N A : Matrix (Fin d) (Fin r) ℝ) :
    (∑ i, ∑ j, N i j * A i j) ≤ frob N * frob A := by
  have H := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin r))
    (fun p => N p.1 p.2) (fun p => A p.1 p.2)
  simpa [frob,Fintype.sum_prod_type] using H

theorem cg_protocol_resid_coord_integrable {d m : ℕ} (μ : Measure (Vec d × Bool))
    (hμ : GaussMarginal μ) (P : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) :
    Integrable (fun p => resid P p.1 i) μ := by
  let A : Matrix (Fin d) (Fin d) ℝ := 1 - P*Pᵀ
  let L : Vec d →L[ℝ] ℝ := (PiLp.proj 2 (fun _ : Fin d => ℝ) i).comp
    (LinearMap.toContinuousLinearMap A.toEuclideanLin)
  have H : Integrable L (gauss d) :=
    (IsGaussian.memLp_dual (gauss d) L 2 (by finiteness)).integrable (by norm_num)
  rw [← show μ.map Prod.fst = gauss d from hμ] at H
  have H' := H.comp_measurable measurable_fst
  convert H' using 1
  funext p
  have E : matVec A p.1 = resid P p.1 := by
    unfold A resid
    ext j
    rw [cg_matVec_mul P Pᵀ p.1]
    simp [matVec,Matrix.sub_mulVec]
  change resid P p.1 i = L p.1
  rw [← E]
  rfl

set_option maxHeartbeats 1500000 in
theorem cg_protocol_lift_vec_bound {d m k r : ℕ} (μ : Measure (Vec d × Bool))
    (hμ : GaussMarginal μ) (P : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin d) (Fin r) ℝ) (hN : N ∈ stiefel d r)
    {f : Vec k → Bool} (hf : Measurable f)
    (γ : Vec m → Vec r) (hγ : Measurable γ) (hB : ∀ u, ‖γ u‖ ≤ 4) :
    (∫ p, errInd f P p * ⟪γ (revealed P p.1), matVec Nᵀ (resid P p.1)⟫ ∂μ) ≤
      Real.sqrt r * frob (vecStat μ f P γ) := by
  let E := errInd f P
  have hE : Measurable E := by
    let a := frameRule f (P * coordFrame m k)
    have ha : Measurable a := hf.comp (cg_matVec_continuous _).measurable
    have hp : MeasurableSet {p : Vec d × Bool | a p.1 ≠ p.2} :=
      (measurableSet_eq_fun (ha.comp measurable_fst) measurable_snd).compl
    have H : E = ({p : Vec d × Bool | a p.1 ≠ p.2}).indicator (fun _ => (1:ℝ)) := by
      funext p
      change errInd f P p = _
      rw [cg_protocol_err_as_base]
      change ind (decide (a p.1 ≠ p.2)) = _
      by_cases h : a p.1 ≠ p.2 <;> simp [h,ind]
    rw [H]
    exact measurable_const.indicator hp
  have heb (p : Vec d × Bool) : 0 ≤ E p ∧ E p ≤ 1 := cg_ind_bounds _
  have hG (j : Fin r) : Measurable (fun p : Vec d × Bool => γ (revealed P p.1) j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) j).measurable.comp
      (hγ.comp ((cg_matVec_continuous Pᵀ).measurable.comp measurable_fst))
  have hi (i : Fin d) (j : Fin r) : Integrable (fun p => matObs f P γ p i j) μ := by
    have H := cg_protocol_resid_coord_integrable μ hμ P i
    have hm := (H.aestronglyMeasurable.mul (hG j).aestronglyMeasurable).mul hE.aestronglyMeasurable
    apply (H.norm.const_mul 4).mono' hm
    filter_upwards [] with p
    change ‖resid P p.1 i * γ (revealed P p.1) j * E p‖ ≤ 4 * ‖resid P p.1 i‖
    rw [norm_mul,norm_mul,Real.norm_eq_abs (E p),abs_of_nonneg (heb p).1]
    have hG' := (PiLp.norm_apply_le (γ (revealed P p.1)) j).trans (hB _)
    calc
      _ ≤ ‖resid P p.1 i‖ * ‖γ (revealed P p.1) j‖ :=
        mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (heb p).2
      _ ≤ ‖resid P p.1 i‖ * 4 := mul_le_mul_of_nonneg_left hG' (norm_nonneg _)
      _ = _ := mul_comm _ _
  have heq (p : Vec d × Bool) :
      E p * ⟪γ (revealed P p.1),matVec Nᵀ (resid P p.1)⟫ =
        ∑ i, ∑ j, N i j * matObs f P γ p i j := by
    simp only [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    change E p * (γ (revealed P p.1) j * (∑ i, N i j * resid P p.1 i)) = _
    simp only [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = N i j * (resid P p.1 i * γ (revealed P p.1) j * E p)
    ring
  change (∫ p,E p * _ ∂μ) ≤ _
  simp_rw [heq]
  rw [integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => (hi i j).const_mul (N i j)))]
  have he (i : Fin d) : (∫ p,∑ j,N i j * matObs f P γ p i j ∂μ) =
      ∑ j,N i j * vecStat μ f P γ i j := by
    rw [integral_finset_sum _ (fun j _ => (hi i j).const_mul (N i j))]
    simp_rw [integral_const_mul]
    rfl
  simp_rw [he]
  simpa [cg_stiefel_frob hN] using cg_protocol_matrix_cauchy N (vecStat μ f P γ)

end CondGeoVerif

end CGSource56

-- CGLiftJointCert
section CGSource57

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

set_option maxHeartbeats 1300000 in
theorem cg_protocol_joint_lift_with_envelope {d m k r : ℕ} (μ : Measure (Vec d × Bool))
    [IsProbabilityMeasure μ] (hμ : GaussMarginal μ)
    (P : Matrix (Fin d) (Fin m) ℝ) (N : Matrix (Fin d) (Fin r) ℝ)
    (hP : P ∈ stiefel d m) (hN : N ∈ stiefel d r) (hPN : Pᵀ*N=0)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ)
    {f g : Vec k → Bool} (hf : Measurable f) (hg : Measurable g)
    {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2)
    (α : Vec m → ℝ) (γ : Vec m → Vec r) (hα : Measurable α) (hγ : Measurable γ)
    (hdual : ∀ u, IsDualMin η (condDisagree f g C R u) (α u) (γ u)) :
    risk μ (frameRule f (P * coordFrame m k)) - risk μ (frameRule g (P*C+N*R)) ≤
      liftEnvelope η f g C R + 2 * scalarStat μ η f P α +
      2 * Real.sqrt r * frob (vecStat μ f P γ) := by
  have hD := cg_protocol_disagree_measurable hf hg C R
  have hDu (u : Vec m) : Measurable (condDisagree f g C R u) := by
    have H : Measurable (fun z : Vec r => (u,z)) := measurable_const.prodMk measurable_id
    exact hD.comp H
  have hγb (u : Vec m) : ‖γ u‖ ≤ 4 :=
    (cg_protocol_dual_min_bounds (hDu u) h0 h1 (α u) (γ u) (hdual u)).2.2.trans
      (cg_protocol_dual_bound_lt_four h1).le
  have H := cg_protocol_lift_cert_with_inner μ hμ P N hP hN hPN C R hf hg h0 h1 α γ hα hγ hdual
  have J := cg_protocol_lift_vec_bound μ hμ P N hN hf γ hγ hγb
  linarith only [H,J]

end CondGeoVerif

end CGSource57

-- CGStackGeometry
section CGSource58

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace MatrixOrder

namespace CondGeoVerif

def cgStackRows {m r k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ)
    (Y : Matrix (Fin r) (Fin k) ℝ) : Matrix (Fin (m+r)) (Fin k) ℝ :=
  fun i j => Fin.addCases (fun a => X a j) (fun b => Y b j) i

theorem cg_protocol_stack_gram {m r k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ)
    (Y : Matrix (Fin r) (Fin k) ℝ) :
    (cgStackRows X Y)ᵀ * (cgStackRows X Y) = Xᵀ*X+Yᵀ*Y := by
  ext i j
  simp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.add_apply,Fin.sum_univ_add,cgStackRows]

theorem cg_protocol_stack_value {m r k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ)
    (Y : Matrix (Fin r) (Fin k) ℝ) (z : Vec (m+r)) :
    matVec (cgStackRows X Y)ᵀ z = matVec Xᵀ (splitU z) + matVec Yᵀ (splitZ z) := by
  ext i
  change (∑ j, cgStackRows X Y j i * z j) =
    (∑ j, X j i * splitU z j) + ∑ j,Y j i * splitZ z j
  simp [Fin.sum_univ_add,cgStackRows,cg_splitU_coord,splitZ]

theorem cg_protocol_inner_split {m r : ℕ} (a z : Vec (m+r)) :
    ⟪a,z⟫ = ⟪splitU (k:=m) (D:=r) a,splitU z⟫ + ⟪splitZ a,splitZ z⟫ := by
  simp [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_add,cg_splitU_coord,splitZ]

theorem cg_protocol_coord_projector {m k : ℕ} (h : k ≤ m) :
    let V := coordFrame m k
    let Q := 1 - V*Vᵀ
    Qᵀ = Q ∧ Q*Q = Q ∧ Vᵀ*Q = 0 := by
  intro V Q
  have hV : Vᵀ*V = 1 := cg_corr_coord_stiefel h
  have hs : Qᵀ = Q := by simp [Q, Matrix.transpose_mul]
  have hprod : Vᵀ*Q = 0 := by
    unfold Q
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hV,Matrix.one_mul,sub_self]
  refine ⟨hs,?_,hprod⟩
  have H := calc
    (V*Vᵀ)*Q = V*(Vᵀ*Q) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hprod,Matrix.mul_zero]
  change (1-V*Vᵀ)*Q = Q
  rw [Matrix.sub_mul,Matrix.one_mul,H,sub_zero]

theorem cg_protocol_revealed_reconstruct {m k : ℕ} (h : k ≤ m) :
    let V := coordFrame m k
    let Q := 1-V*Vᵀ
    (((gauss k).prod (gauss m)).map (fun p => matVec V p.1 + matVec Q p.2)) = gauss m := by
  intro V Q
  have hQ : Qᵀ = Q ∧ Q*Q = Q ∧ Vᵀ*Q = 0 := cg_protocol_coord_projector h
  let W := cgStackRows Vᵀ Q
  have hW : W ∈ stiefel (k+m) m := by
    change Wᵀ*W = 1
    rw [cg_protocol_stack_gram,Matrix.transpose_transpose,hQ.1,hQ.2.1]
    change V*Vᵀ + (1-V*Vᵀ) = 1
    abel
  have hm : Measurable (fun p : Vec k × Vec m => matVec V p.1 + matVec Q p.2) := (((cg_matVec_continuous V).measurable).comp
    (measurable_fst : Measurable (Prod.fst : Vec k × Vec m → Vec k))).add
      ((cg_matVec_continuous Q).measurable.comp measurable_snd)
  rw [← cg_gauss_split_blocks k m,Measure.map_map hm
    (cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable)]
  have heq : (fun p : Vec k × Vec m => matVec V p.1 + matVec Q p.2) ∘
    (fun z : Vec (k+m) => (splitU z,splitZ z)) = matVec Wᵀ := by
    funext z
    have H := (cg_protocol_stack_value Vᵀ Q z).symm
    simpa [W,Matrix.transpose_transpose,hQ.1] using H
  rw [heq,cg_gauss_frame_map hW]

end CondGeoVerif

end CGSource58

-- CGEqualNormTransport
section CGSource59

namespace CondGeoVerif

/-- Two maps with equal output norms differ by an ambient orthogonal change of coordinates.
This also covers singular matrices and maps with nontrivial kernel. -/
theorem cg_equal_norm_global_isometry {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (F G : E →ₗ[ℝ] V) (h : ∀ x, ‖F x‖ = ‖G x‖) :
    ∃ U : V ≃ₗᵢ[ℝ] V, ∀ x, U (F x) = G x := by
  have hk : LinearMap.ker F ≤ LinearMap.ker G := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact norm_eq_zero.mp (by simpa [hx] using (h x).symm)
  let W : LinearMap.range F →ₗ[ℝ] V :=
    ((LinearMap.ker F).liftQ G hk).comp F.quotKerEquivRange.symm.toLinearMap
  have hW (x : E) (hx : F x ∈ LinearMap.range F) : W ⟨F x,hx⟩ = G x := by
    change (LinearMap.ker F).liftQ G hk (F.quotKerEquivRange.symm ⟨F x,hx⟩) = _
    rw [F.quotKerEquivRange_symm_apply_image]
    rfl
  have hn (y : LinearMap.range F) : ‖W y‖ = ‖y‖ := by
    obtain ⟨y,hy⟩ := y
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp hy
    let y' : LinearMap.range F := ⟨F x,LinearMap.mem_range_self F x⟩
    have H : y' = ⟨y,hy⟩ := Subtype.ext hx
    rw [← H]
    change ‖W ⟨F x,LinearMap.mem_range_self F x⟩‖ = ‖F x‖
    exact (congrArg norm (hW x (LinearMap.mem_range_self F x))).trans (h x).symm
  let W₀ : LinearMap.range F →ₗᵢ[ℝ] V := ⟨W,hn⟩
  let Q : V →ₗᵢ[ℝ] V := W₀.extend
  have hQ : Function.Surjective Q :=
    LinearMap.injective_iff_surjective.mp Q.injective
  refine ⟨LinearIsometryEquiv.ofSurjective Q hQ,fun x => ?_⟩
  change Q (F x) = G x
  have HR : F x ∈ LinearMap.range F := LinearMap.mem_range_self F x
  exact (W₀.extend_apply ⟨F x,HR⟩).trans (hW x HR)

end CondGeoVerif

end CGSource59

-- CGDenseAllocation
section CGSource60

set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CondGeoVerif

theorem cg_obj_l1_bound {r : ℕ} {e f : Vec r → ℝ} (he : Measurable e) (hf : Measurable f)
    (he1 : ∀ z, 0 ≤ e z ∧ e z ≤ 1) (hf1 : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    {D : Vec r → Bool} (hD : Measurable D) :
    |cgObj D e-cgObj D f| ≤ ∫ z, dist (e z) (f z) ∂(gauss r) := by
  have hi := cg_bounded_obj_integrable he he1 hD
  have hj := cg_bounded_obj_integrable hf hf1 hD
  have hm := ((cg_bounded_alloc_integrable he he1).sub (cg_bounded_alloc_integrable hf hf1)).norm
  unfold cgObj
  rw [← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (hi.sub hj).norm (by simpa only [dist_eq_norm,Pi.sub_apply] using hm) fun z => ?_
  rw [← sub_mul,norm_mul,dist_eq_norm,Real.norm_eq_abs (ind (D z)),
    abs_of_nonneg (cg_ind_bounds _).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (cg_ind_bounds _).2

noncomputable def allocLp {r : ℕ} {η : ℝ} {j : Fin 2} (e : errorAllocs j η r) :
    Lp ℝ 1 (gauss r) :=
  (cg_bounded_alloc_integrable e.2.1 e.2.2.1).toL1 e.1

theorem allocLp_ae {r : ℕ} {η : ℝ} {j : Fin 2} (e : errorAllocs j η r) :
    allocLp e =ᵐ[gauss r] e.1 :=
  (cg_bounded_alloc_integrable e.2.1 e.2.2.1).coeFn_toL1

theorem allocLp_dist_eq {r : ℕ} {η : ℝ} {j : Fin 2} (e f : errorAllocs j η r) :
    dist (allocLp e) (allocLp f) = ∫ z, dist (e.1 z) (f.1 z) ∂(gauss r) := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [allocLp_ae e,allocLp_ae f] with z h1 h2
  rw [h1,h2]

theorem cg_has_dense_allocs {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∃ seq : ℕ → errorAllocs j η r,
      ∀ e : errorAllocs j η r, ∀ δ > (0 : ℝ),
        ∃ n, dist (allocLp e) (allocLp (seq n)) < δ := by
  let T := Set.range (allocLp (r:=r) (η:=η) (j:=j))
  let v : errorAllocs j η r := ⟨fun _ => η,cg_const_alloc j hη0 hη1⟩
  letI : Nonempty T := ⟨⟨allocLp v,⟨v,rfl⟩⟩⟩
  letI : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology (Lp ℝ 1 (gauss r)) := inferInstance
  let u : ℕ → T := TopologicalSpace.denseSeq T
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq T
  have hchoose (n : ℕ) : ∃ v, allocLp v = (u n).val := (u n).property
  choose seq hseq using hchoose
  refine ⟨seq,fun e δ hδ => ?_⟩
  let b : T := ⟨allocLp e,⟨e,rfl⟩⟩
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hu b δ hδ
  refine ⟨n,?_⟩
  rw [hseq]
  exact hn

theorem cg_obj_approx_with_dense {r : ℕ} {η : ℝ} {j : Fin 2}
    (seq : ℕ → errorAllocs j η r)
    (hseq : ∀ e : errorAllocs j η r, ∀ δ > (0 : ℝ), ∃ n, dist (allocLp e) (allocLp (seq n)) < δ)
    (e : errorAllocs j η r) {D : Vec r → Bool} (hD : Measurable D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, cgObj D e.1 - δ < cgObj D (seq n).1 := by
  obtain ⟨n,hn⟩ := hseq e δ hδ
  have hb := cg_obj_l1_bound e.2.1 (seq n).2.1 e.2.2.1 (seq n).2.2.1 hD
  rw [← allocLp_dist_eq e (seq n)] at hb
  exact ⟨n,by linarith [le_abs_self (cgObj D e.1-cgObj D (seq n).1)]⟩

theorem cg_Mprog_eq_iSup {r : ℕ} {η : ℝ} {j : Fin 2}
    (seq : ℕ → errorAllocs j η r)
    (hseq : ∀ e : errorAllocs j η r, ∀ δ > (0 : ℝ), ∃ n, dist (allocLp e) (allocLp (seq n)) < δ)
    {D : Vec r → Bool} (hD : Measurable D) :
    Mprog j η D = ⨆ n, cgObj D (seq n).1 := by
  have hb : BddAbove (range fun n => cgObj D (seq n).1) := by
    refine ⟨1,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (cg_obj_range (seq n).2.1 (seq n).2.2.1 hD).2
  apply le_antisymm
  · change sSup (cgObj D '' errorAllocs j η r) ≤ (⨆ n, cgObj D (seq n).1)
    have hne : (cgObj D '' errorAllocs j η r).Nonempty :=
      ⟨cgObj D (seq 0).1,⟨(seq 0).1,(seq 0).2,rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨e,he,rfl⟩
    by_contra! h
    let δ := (cgObj D e - (⨆ n, cgObj D (seq n).1))/2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨n,hn⟩ := cg_obj_approx_with_dense seq hseq ⟨e,he⟩ hD hδ
    have hh := le_ciSup hb n
    dsimp [δ] at hn
    linarith
  · apply ciSup_le
    intro n
    exact le_csSup (cg_Mprog_bdd j η hD) ⟨(seq n).1,(seq n).2,rfl⟩

theorem cg_obj_param_measurable {A : Type*} [MeasurableSpace A] {r : ℕ}
    (D : A → Vec r → Bool) (hD : Measurable (fun p : A × Vec r => D p.1 p.2))
    (e : Vec r → ℝ) (he : Measurable e) :
    Measurable (fun u => cgObj (D u) e) := by
  have hm : Measurable (fun p : A × Vec r => e p.2 * ind (D p.1 p.2)) :=
    (he.comp measurable_snd).mul (cg_ind_measurable.comp hD)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=gauss r)).measurable

theorem cg_Mprog_param_measurable {A : Type*} [MeasurableSpace A] {r : ℕ}
    (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (D : A → Vec r → Bool) (hD : Measurable (fun p : A × Vec r => D p.1 p.2)) :
    Measurable (fun u => Mprog j η (D u)) := by
  obtain ⟨seq,hseq⟩ := cg_has_dense_allocs (r:=r) j hη0 hη1
  have hh : (fun u => Mprog j η (D u)) = fun u => ⨆ n, cgObj (D u) (seq n).1 := by
    funext u
    exact cg_Mprog_eq_iSup seq hseq (hD.comp (measurable_const.prodMk measurable_id))
  rw [hh]
  exact Measurable.iSup fun n => cg_obj_param_measurable D hD _ (seq n).2.1

end CondGeoVerif
end CGSource60

-- CGConditionalWeakDual
section CGSource61

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace CondGeoVerif

set_option maxHeartbeats 1200000 in
/-- Moving a mean-zero linear term from hidden into revealed coordinates does not
change its average dual cost. This bound avoids selecting or transporting primal maximizers. -/
theorem cg_protocol_conditional_average_upper {s r : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (D : Vec s × Vec r → Bool) (hD : Measurable D)
    (a : ℝ) (b : Vec s) (c : Vec r) :
    (∫ u, Mprog 1 η (fun z => D (u,z)) ∂gauss s) ≤
    η*a + ∫ p,max (ind (D p) - a - ⟪b,p.1⟫ - ⟪c,p.2⟫) 0 ∂((gauss s).prod (gauss r)) := by
  let G := (gauss s).prod (gauss r)
  let L (p : Vec s × Vec r) := ind (D p) - a - ⟪b,p.1⟫ - ⟪c,p.2⟫
  let H (p : Vec s × Vec r) := max (L p) 0
  let W (u : Vec s) := Mprog 1 η (fun z => D (u,z))
  have hDu (u : Vec s) : Measurable (fun z => D (u,z)) := hD.comp (measurable_const.prodMk measurable_id)
  have hWm : Measurable W := cg_Mprog_param_measurable 1 h0 h1 (fun u z => D (u,z)) hD
  have hW : Integrable W (gauss s) :=
    cg_bounded_alloc_integrable hWm (fun u => cg_Mprog_bounds 1 h0 h1 (hDu u))
  have hIm : Measurable (fun p => ind (D p)) := cg_ind_measurable.comp hD
  have hI : Integrable (fun p => ind (D p)) G := by
    apply Integrable.of_bound hIm.aestronglyMeasurable 1
    filter_upwards [] with p
    rw [Real.norm_eq_abs,abs_of_nonneg (cg_ind_bounds _).1]
    exact (cg_ind_bounds _).2
  have hb := cg_protocol_inner_integrable b
  have hc := cg_protocol_inner_integrable c
  have hbm : Measurable (fun u => ⟪b,u⟫) := (innerSL ℝ b).continuous.measurable
  have hcm : Measurable (fun z => ⟪c,z⟫) := (innerSL ℝ c).continuous.measurable
  have hLm : Measurable L := ((hIm.sub_const a).sub (hbm.comp measurable_fst)).sub
    (hcm.comp measurable_snd)
  have hLi : Integrable L G := ((hI.sub (integrable_const a)).sub (hb.comp_fst (gauss r))).sub
    (hc.comp_snd (gauss s))
  have hH : Integrable H G := by
    apply hLi.norm.mono' (hLm.max measurable_const).aestronglyMeasurable
    filter_upwards [] with p
    change ‖max (L p) 0‖ ≤ ‖L p‖
    by_cases h : 0 ≤ L p
    · rw [max_eq_left h]
    · simp [max_eq_right (le_of_not_ge h)]
  have hb0 : (∫ u, ⟪b,u⟫ ∂gauss s) = 0 := integral_strongDual_stdGaussian (innerSL ℝ b)
  let K (u : Vec s) := η * (a + ⟪b,u⟫) + ∫ z,H (u,z) ∂gauss r
  have hAB : Integrable (fun u : Vec s => η * (a + ⟪b,u⟫)) (gauss s) :=
    ((integrable_const a).add hb).const_mul η
  have hJ : Integrable (fun u => ∫ z,H (u,z) ∂gauss r) (gauss s) := hH.integral_prod_left
  have hK : Integrable K (gauss s) := hAB.add hJ
  have hk (u : Vec s) : W u ≤ K u := by
    apply (cg_protocol_weak_duality (hDu u) h0 h1 (a+⟪b,u⟫) c).trans_eq
    unfold K dualObj
    congr 1
    apply integral_congr_ae
    filter_upwards [] with z
    unfold H L
    congr 1
    ring
  have HH := integral_mono hW hK hk
  change _ ≤ (∫ u, η * (a + ⟪b,u⟫) + ∫ z, H (u,z) ∂gauss r ∂gauss s) at HH
  have hsep := integral_add hAB hJ
  change (∫ u, η * (a + ⟪b,u⟫) + ∫ z, H (u,z) ∂gauss r ∂gauss s) =
    (∫ u, η * (a + ⟪b,u⟫) ∂gauss s) + ∫ u, (∫ z, H (u,z) ∂gauss r) ∂gauss s at hsep
  have ha (u : Vec s) : a + ⟪b,u⟫ = (fun _ : Vec s => a) u + ⟪b,u⟫ := rfl
  rw [hsep,integral_const_mul,← integral_prod H hH] at HH
  have Hsum := integral_add (integrable_const a) hb
  change (∫ u, a + ⟪b,u⟫ ∂gauss s) =
    (∫ _ : Vec s, a ∂gauss s) + ∫ u, ⟪b,u⟫ ∂gauss s at Hsum
  rw [Hsum,hb0,add_zero] at HH
  simpa [H,L] using HH

end CondGeoVerif

end CGSource61

-- CGGaussianHingeRotation
section CGSource62

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_equal_adjoint_rotate {k n : ℕ} (F G : Vec n →L[ℝ] Vec k)
    (h : ∀ x, ‖F.adjoint x‖ = ‖G.adjoint x‖) :
    ∃ U : Vec n ≃ₗᵢ[ℝ] Vec n, ∀ z, G (U z) = F z := by
  obtain ⟨U,hU⟩ := cg_equal_norm_global_isometry F.adjoint.toLinearMap G.adjoint.toLinearMap h
  refine ⟨U,fun z => ?_⟩
  apply ext_inner_left ℝ
  intro t
  change ⟪t,G (U z)⟫ = ⟪t,F z⟫
  rw [← G.adjoint_inner_left,← F.adjoint_inner_left]
  have E : U (F.adjoint t) = G.adjoint t := hU t
  exact (congrArg (fun w : Vec n => ⟪w,U z⟫) E.symm).trans (U.inner_map_map _ _)

theorem cg_protocol_rotated_hinge_eval {k n : ℕ} (F G : Vec n →L[ℝ] Vec k)
    (h : ∀ x, ‖F.adjoint x‖ = ‖G.adjoint x‖) (D : Vec k → Bool) (hD : Measurable D)
    (a : ℝ) (v : Vec n) :
    ∃ w : Vec n,
      (∫ z,max (ind (D (G z)) - a - ⟪w,z⟫) 0 ∂gauss n) =
      (∫ z,max (ind (D (F z)) - a - ⟪v,z⟫) 0 ∂gauss n) := by
  obtain ⟨U,hU⟩ := cg_protocol_equal_adjoint_rotate F G h
  refine ⟨U v,?_⟩
  let L (z : Vec n) := max (ind (D (G z)) - a - ⟪U v,z⟫) 0
  have hm : Measurable L := (((cg_ind_measurable.comp (hD.comp G.continuous.measurable)).sub_const a).sub
    (innerSL ℝ (U v)).continuous.measurable).max measurable_const
  change (∫ z,L z ∂gauss n) = _
  have hmap : (gauss n).map U = gauss n := stdGaussian_map U
  calc
    _ = ∫ z,L z ∂((gauss n).map U) := congrArg
      (fun μ : Measure (Vec n) => ∫ z,L z ∂μ) hmap.symm
    _ = ∫ z,L (U z) ∂gauss n :=
      integral_map U.continuous.measurable.aemeasurable hm.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp [L,hU,U.inner_map_map]

end CondGeoVerif

end CGSource62

-- CGStackCanonical
section CGSource63

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace MatrixOrder

namespace CondGeoVerif

theorem cg_protocol_equal_gram_equal_norm {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℝ)
    (h : Xᵀ*X = Yᵀ*Y) (z : Vec k) : ‖matVec X z‖ = ‖matVec Y z‖ := by
  have E : ‖matVec X z‖^2 = ‖matVec Y z‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,cg_matVec_adjoint,
      cg_matVec_mul,h]
    rw [← cg_matVec_mul,cg_matVec_adjoint]
  nlinarith [norm_nonneg (matVec X z),norm_nonneg (matVec Y z)]

theorem cg_protocol_stack_canonical {m k r : ℕ} (h : k ≤ m)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ)
    (hCR : Cᵀ*C + Rᵀ*R = 1) :
    let V := coordFrame m k
    let Q := 1-V*Vᵀ
    let A := Vᵀ*C
    let B := cgStackRows (Q*C) R
    let F := cgStackRows (V*sqrtGram A) (0 : Matrix (Fin r) (Fin k) ℝ)
    IsContraction A ∧ Bᵀ*B = Fᵀ*F := by
  intro V Q A B F
  have hQ : Qᵀ = Q ∧ Q*Q = Q ∧ Vᵀ*Q = 0 := cg_protocol_coord_projector h
  have hV : Vᵀ*V = 1 := cg_corr_coord_stiefel h
  have hE : (Q*C)ᵀ*(Q*C) = Cᵀ*(Q*C) := by
    rw [Matrix.transpose_mul,hQ.1,Matrix.mul_assoc,← Matrix.mul_assoc Q Q C,hQ.2.1]
  have hB : Bᵀ*B = 1-Aᵀ*A := by
    unfold B A
    rw [cg_protocol_stack_gram,hE,Matrix.transpose_mul,Matrix.transpose_transpose]
    change Cᵀ*((1 - V*Vᵀ)*C)+Rᵀ*R = 1-(Cᵀ*V)*(Vᵀ*C)
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_assoc Cᵀ V (Vᵀ*C),
      Matrix.mul_assoc (V : Matrix (Fin m) (Fin k) ℝ) Vᵀ C, ← hCR]
    abel
  have hA : IsContraction A := by
    change (1-Aᵀ*A).PosSemidef
    rw [← hB]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hs : sqrtGram A * sqrtGram A = 1 - Aᵀ * A :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hA)
  refine ⟨hA,?_⟩
  rw [hB]
  unfold F
  rw [cg_protocol_stack_gram,Matrix.transpose_zero,Matrix.zero_mul,add_zero]
  symm
  rw [Matrix.transpose_mul,cg_sqrtGram_symm,Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᵀ V (sqrtGram A),hV,Matrix.one_mul,hs]

end CondGeoVerif

end CGSource63

-- CGLiftSection
section CGSource64

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_matrix_gram_rotation {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℝ)
    (h : Xᵀ*X = Yᵀ*Y) :
    ∃ U : Vec n ≃ₗᵢ[ℝ] Vec n, ∀ z, matVec Yᵀ (U z) = matVec Xᵀ z := by
  obtain ⟨U,hU⟩ := cg_equal_norm_global_isometry X.toEuclideanLin Y.toEuclideanLin
    (fun z => cg_protocol_equal_gram_equal_norm X Y h z)
  refine ⟨U,fun z => ext_inner_left ℝ fun t => ?_⟩
  rw [← cg_matVec_adjoint,← cg_matVec_adjoint]
  have E : U (matVec X t) = matVec Y t := hU t
  exact (congrArg (fun w : Vec n => ⟪w,U z⟫) E.symm).trans (U.inner_map_map _ _)

set_option maxHeartbeats 1500000 in
theorem cg_protocol_lift_section_compare {m r k : ℕ} {η : ℝ}
    (h0 : 0 < η) (h1 : η < 1 / 2)
    (X : Matrix (Fin m) (Fin k) ℝ) (Y : Matrix (Fin r) (Fin k) ℝ)
    (V : Matrix (Fin (m+r)) (Fin k) ℝ) (hV : V ∈ stiefel (m+r) k)
    (S : Matrix (Fin k) (Fin k) ℝ)
    (hGram : (V*S)ᵀ*(V*S) = (cgStackRows X Y)ᵀ*(cgStackRows X Y))
    (D : Vec k → Bool) (hD : Measurable D) :
    let E (p : Vec m × Vec r) := D (matVec Xᵀ p.1 + matVec Yᵀ p.2)
    let Dc (z : Vec k) := D (matVec Sᵀ z)
    (∫ u, Mprog 1 η (fun z => E (u,z)) ∂gauss m) ≤ Mprog 1 η Dc ∧
    (∫ p, ind (E p) ∂((gauss m).prod (gauss r))) = ∫ z, ind (Dc z) ∂gauss k := by
  intro E Dc
  have hDc : Measurable Dc := hD.comp (cg_matVec_continuous Sᵀ).measurable
  have hE : Measurable E := hD.comp
    (((cg_matVec_continuous Xᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous Yᵀ).measurable.comp measurable_snd))
  let Ψ (z : Vec (m+r)) := (splitU z,splitZ z)
  have hΨ : Measurable Ψ := cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  let G := cgStackRows X Y
  obtain ⟨U,hU⟩ := cg_protocol_matrix_gram_rotation (V*S) G hGram
  have hU' (z : Vec (m+r)) : E (Ψ (U z)) = Dc (matVec Vᵀ z) := by
    change D (matVec Xᵀ (splitU (U z)) + matVec Yᵀ (splitZ (U z))) = D (matVec Sᵀ (matVec Vᵀ z))
    rw [← cg_protocol_stack_value,show cgStackRows X Y = G from rfl,hU,Matrix.transpose_mul,cg_matVec_mul]
  have hrot : (gauss (m+r)).map U = gauss (m+r) := stdGaussian_map U
  have hsplit : (gauss (m+r)).map Ψ = (gauss m).prod (gauss r) := cg_gauss_split_blocks m r
  let F (z : Vec (m+r)) := matVec Vᵀ z
  have hF : Measurable F := (cg_matVec_continuous Vᵀ).measurable
  have hFlaw : (gauss (m+r)).map F = gauss k := cg_gauss_frame_map hV
  constructor
  · obtain ⟨a,c,_,ho⟩ := cg_protocol_exact_dual hDc h0 h1
    let w := U (matVec V c)
    let b := splitU (k:=m) (D:=r) w
    let e := splitZ (k:=m) (D:=r) w
    let H (p : Vec m × Vec r) := max (ind (E p) - a - ⟪b,p.1⟫ - ⟪e,p.2⟫) 0
    have Hm : Measurable H := (((((cg_ind_measurable.comp hE).sub_const a).sub
      ((innerSL ℝ b).continuous.measurable.comp measurable_fst)).sub
      ((innerSL ℝ e).continuous.measurable.comp measurable_snd)).max measurable_const)
    apply (cg_protocol_conditional_average_upper h0.le (by linarith) E hE a b e).trans
    rw [ho]
    change η*a + (∫ p,H p ∂((gauss m).prod (gauss r))) ≤ dualObj η Dc a c
    unfold dualObj
    apply add_le_add_right
    apply le_of_eq
    rw [← hsplit, integral_map hΨ.aemeasurable Hm.aestronglyMeasurable]
    calc
      _ = ∫ z, H (Ψ z) ∂((gauss (m+r)).map U) :=
        congrArg (fun μ : Measure (Vec (m+r)) => ∫ z,H (Ψ z) ∂μ) hrot.symm
      _ = ∫ z,H (Ψ (U z)) ∂gauss (m+r) :=
        integral_map U.continuous.measurable.aemeasurable (Hm.comp hΨ).aestronglyMeasurable
      _ = ∫ z, max (ind (Dc (F z))-a-⟪c,F z⟫) 0 ∂gauss (m+r) := by
        apply integral_congr_ae
        filter_upwards [] with z
        change max (ind (E (Ψ (U z))) - a - ⟪b,splitU (U z)⟫ - ⟪e,splitZ (U z)⟫) 0 = _
        rw [hU']
        have eqInner : ⟪b,splitU (U z)⟫ + ⟪e,splitZ (U z)⟫ = ⟪c,F z⟫ := by
          calc
            _ = ⟪w,U z⟫ := (cg_protocol_inner_split w (U z)).symm
            _ = ⟪matVec V c,z⟫ := U.inner_map_map _ _
            _ = _ := cg_matVec_adjoint V c z
        congr 1
        linarith only [eqInner]
      _ = _ := by
        let J (z : Vec k) := max (ind (Dc z)-a-⟪c,z⟫) 0
        have hJ : Measurable J := (((cg_ind_measurable.comp hDc).sub_const a).sub
          (innerSL ℝ c).continuous.measurable).max measurable_const
        exact (integral_map hF.aemeasurable hJ.aestronglyMeasurable).symm.trans
          (congrArg (fun μ : Measure (Vec k) => ∫ z,J z ∂μ) hFlaw)
  · rw [← hsplit,integral_map (f := fun p : Vec m × Vec r => ind (E p)) hΨ.aemeasurable (cg_ind_measurable.comp hE).aestronglyMeasurable]
    calc
      _ = ∫ z,ind (E (Ψ z)) ∂((gauss (m+r)).map U) :=
        congrArg (fun μ : Measure (Vec (m+r)) => ∫ z,ind (E (Ψ z)) ∂μ) hrot.symm
      _ = ∫ z,ind (E (Ψ (U z))) ∂gauss (m+r) :=
        integral_map U.continuous.measurable.aemeasurable
          (cg_ind_measurable.comp (hE.comp hΨ)).aestronglyMeasurable
      _ = ∫ z,ind (Dc (F z)) ∂gauss (m+r) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [hU']
      _ = _ := by
        exact (integral_map hF.aemeasurable (cg_ind_measurable.comp hDc).aestronglyMeasurable).symm.trans
          (congrArg (fun μ : Measure (Vec k) => ∫ z,ind (Dc z) ∂μ) hFlaw)

end CondGeoVerif

end CGSource64

-- CGSelection
section CGSource65

set_option autoImplicit false
open Set MeasureTheory

namespace CondGeoVerif

theorem cg_measurable_first {A : Type*} [MeasurableSpace A]
    (P : A → ℕ → Prop) (hP : ∀ n, MeasurableSet {u | P u n}) (h : ∀ u, ∃ n, P u n) :
    ∃ choice : A → ℕ, Measurable choice ∧ ∀ u, P u (choice u) := by
  classical
  let c : A → ℕ := fun u => Nat.find (h u)
  refine ⟨c,measurable_to_countable' (fun n => ?_),fun u => Nat.find_spec (h u)⟩
  have he : c ⁻¹' ({n} : Set ℕ) = {u | P u n} ∩ ⋂ i : Fin n, {u | ¬ P u i.val} := by
    ext u
    change c u=n ↔ u ∈ _
    rw [Set.mem_inter_iff,Set.mem_iInter]
    change c u=n ↔ P u n ∧ ∀ i : Fin n, ¬ P u i.val
    rw [show c u = Nat.find (h u) by rfl,Nat.find_eq_iff]
    exact and_congr_right (fun _ => ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩)
  rw [he]
  exact (hP n).inter (MeasurableSet.iInter fun i => (hP i.val).compl)

theorem cg_joint_select {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (s : A → ℕ) (hs : Measurable s) (f : ℕ → B → C) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun p : A × B => f (s p.1) p.2) := by
  have hf' : Measurable (fun p : ℕ×B => f p.1 p.2) :=
    measurable_from_prod_countable_right hf
  exact hf'.comp ((hs.comp measurable_fst).prodMk measurable_snd)

theorem cg_near_optimal_allocations {A : Type*} [MeasurableSpace A] {r : ℕ}
    (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (D : A → Vec r → Bool) (hD : Measurable (fun p : A × Vec r => D p.1 p.2))
    (ξ : ℝ) (hξ : 0 < ξ) :
    (∃ e : A → Vec r → ℝ, Measurable (fun p : A × Vec r => e p.1 p.2) ∧
      ∀ u, e u ∈ errorAllocs j η r ∧ Mprog j η (D u) - ξ ≤ cgObj (D u) (e u)) ∧
    Measurable (fun u => Mprog j η (D u)) := by
  obtain ⟨seq,hseq⟩ := cg_has_dense_allocs (r:=r) j hη0 hη1
  let P := fun u n => Mprog j η (D u)-ξ < cgObj (D u) (seq n).1
  have hm := cg_Mprog_param_measurable j hη0 hη1 D hD
  have hP (n : ℕ) : MeasurableSet {u | P u n} :=
    measurableSet_lt (hm.sub measurable_const) (cg_obj_param_measurable D hD _ (seq n).2.1)
  have he (u : A) : ∃ n, P u n := by
    have hu : Measurable (D u) := hD.comp (measurable_const.prodMk measurable_id)
    have hb : BddAbove (range fun n => cgObj (D u) (seq n).1) := by
      refine ⟨1,?_⟩
      rintro _ ⟨n,rfl⟩
      exact (cg_obj_range (seq n).2.1 (seq n).2.2.1 hu).2
    have hs := cg_Mprog_eq_iSup seq hseq hu
    have hn : Mprog j η (D u)-ξ < ⨆ n, cgObj (D u) (seq n).1 := by rw [← hs]; linarith
    exact (lt_ciSup_iff hb).mp hn
  obtain ⟨choice,hchoice,hgood⟩ := cg_measurable_first P hP he
  refine ⟨⟨fun u => (seq (choice u)).1, cg_joint_select choice hchoice
    (fun n => (seq n).1) (fun n => (seq n).2.1),fun u => ⟨(seq (choice u)).2,(hgood u).le⟩⟩,hm⟩

theorem cg_lemma_B_2 {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g)
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : IsContraction A) (j : Fin 2) (ξ : ℝ) (hξ : 0 < ξ) :
    (∃ e : Vec k → Vec k → ℝ, Measurable (fun p : Vec k × Vec k => e p.1 p.2) ∧
      ∀ u, e u ∈ errorAllocs j η k ∧
        Mprog j η (Dfga f g A u) - ξ ≤ ∫ z, e u z * ind (Dfga f g A u z) ∂(gauss k)) ∧
    Measurable (fun u => Mprog j η (Dfga f g A u)) := by
  exact cg_near_optimal_allocations j hη0.le (by linarith) (Dfga f g A) (cg_Dfga_joint f g hf hg A) ξ hξ

end CondGeoVerif
end CGSource65

-- CGMeasurablePreferredMin
section CGSource66


open MeasureTheory Set TopologicalSpace Filter
open scoped Topology

namespace CondGeoVerif

theorem cg_protocol_compact_min_dense {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : ℕ → X) (hs : DenseRange s) (f : X → ℝ) (hf : Continuous f) (p : X)
    (hp : ∀ x, f p ≤ f x) : (⨅ n, f (s n)) = f p := by
  apply le_antisymm _ (le_ciInf (fun i => hp _))
  by_contra! h
  have E : IsOpen (f ⁻¹' Iio (⨅ n, f (s n))) := isOpen_Iio.preimage hf
  obtain ⟨i,hi⟩ := hs.exists_mem_open E ⟨p,h⟩
  have B : BddBelow (range (fun n => f (s n))) := ⟨f p,fun _ ⟨n,hn⟩ => hn ▸ hp _⟩
  exact (not_lt_of_ge (ciInf_le B i)) hi

theorem cg_protocol_measurable_near_min {Θ X : Type*} [MeasurableSpace Θ]
    [PseudoMetricSpace X] [SecondCountableTopology X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    (f : Θ → X → ℝ) (hf : ∀ θ, Continuous (f θ)) (hfm : ∀ x, Measurable (fun θ => f θ x))
    {ε : ℝ} (he : 0 < ε) :
    ∃ a : Θ → X, Measurable a ∧ ∀ θ x, f θ (a θ) ≤ f θ x + ε := by
  classical
  let s := denseSeq X
  have hs : DenseRange s := denseRange_denseSeq X
  let V (θ : Θ) := ⨅ n, f θ (s n)
  have hV : Measurable V := Measurable.iInf (fun i => hfm (s i))
  have hmin (θ : Θ) : ∃ p, V θ = f θ p ∧ ∀ x, f θ p ≤ f θ x := by
    obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn (show (univ : Set X).Nonempty from univ_nonempty)
      (hf θ).continuousOn
    have H (x) : f θ p ≤ f θ x := hp (mem_univ x)
    exact ⟨p,cg_protocol_compact_min_dense s hs _ (hf θ) p H,H⟩
  let good (θ : Θ) (i : ℕ) := f θ (s i) < V θ + ε
  have hex (θ : Θ) : ∃ i, good θ i := by
    obtain ⟨p,hp,_⟩ := hmin θ
    exact hs.exists_mem_open (isOpen_Iio.preimage (hf θ)) ⟨p,by change f θ p < V θ + ε; linarith⟩
  let n (θ : Θ) := Nat.find (hex θ)
  have hn : Measurable n := measurable_find hex (fun i =>
    measurableSet_lt (hfm (s i)) (hV.add_const ε))
  refine ⟨fun θ => s (n θ),Measurable.of_discrete.comp hn,?_⟩
  intro θ x
  have H := Nat.find_spec (hex θ)
  obtain ⟨p,hp,hpx⟩ := hmin θ
  exact (show f θ (s (n θ)) < V θ + ε from H).le.trans
    (by rw [hp]; exact add_le_add_left (hpx x) ε)

set_option maxHeartbeats 850000 in
theorem cg_protocol_measurable_preferred_min {Θ X : Type*} [MeasurableSpace Θ]
    [PseudoMetricSpace X] [SecondCountableTopology X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    (f : Θ → X → ℝ) (hf : ∀ θ, Continuous (f θ)) (hfm : ∀ x, Measurable (fun θ => f θ x))
    (R : X → ℝ) (hR : Continuous R) (hR0 : ∀ x, 0 ≤ R x)
    (hp : ∀ θ, ∃ p, (∀ x, f θ p ≤ f θ x) ∧ (∀ x, f θ x = f θ p → R p ≤ R x) ∧
        ∀ x, f θ x = f θ p → R x = R p → x = p) :
    ∃ a : Θ → X, Measurable a ∧ ∀ θ x, f θ (a θ) ≤ f θ x := by
  classical
  let w (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hw (n) : 0 < w n := by dsimp [w]; positivity
  have hwT : Tendsto w atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  choose p hpMin hpR hpU using hp
  have H (n : ℕ) := cg_protocol_measurable_near_min (fun θ x => f θ x + w n*R x)
    (fun θ => (hf θ).add (continuous_const.mul hR))
    (fun x => (hfm x).add_const _) (ε:=(w n)^2) (sq_pos_of_pos (hw n))
  choose a ha hA using H
  refine ⟨p,?_ ,hpMin⟩
  apply measurable_of_tendsto_metrizable ha
  apply tendsto_pi_nhds.mpr
  intro θ
  apply tendsto_nhds_of_unique_mapClusterPt
  intro x hx
  obtain ⟨ψ,hxT,hψ⟩ := hx.exists_seq_tendsto
  have hW : Tendsto (fun n => w (ψ n)) atTop (𝓝 0) := hwT.comp hψ
  have hF : Tendsto (fun n => f θ (a (ψ n) θ)) atTop (𝓝 (f θ x)) := (hf θ).continuousAt.tendsto.comp hxT
  have hRT : Tendsto (fun n => R (a (ψ n) θ)) atTop (𝓝 (R x)) := hR.continuousAt.tendsto.comp hxT
  have hval (n : ℕ) : f θ (a n θ) ≤ f θ (p θ) + w n*R (p θ) + (w n)^2 := by
    have HH := hA n θ (p θ)
    linarith only [HH,mul_nonneg (hw n).le (hR0 (a n θ))]
  have hpen (n : ℕ) : R (a n θ) ≤ R (p θ) + w n := by
    have HH := hA n θ (p θ)
    apply le_of_mul_le_mul_left _ (hw n)
    nlinarith only [HH,hpMin θ (a n θ)]
  have HF : f θ x ≤ f θ (p θ) := by
    have HT : Tendsto (fun n => f θ (p θ) + w (ψ n)*R (p θ) + (w (ψ n))^2) atTop (𝓝 (f θ (p θ))) := by
      simpa using (tendsto_const_nhds.add (hW.mul_const (R (p θ)))).add (hW.pow 2)
    exact le_of_tendsto_of_tendsto' hF HT (fun n => hval (ψ n))
  have HR : R x ≤ R (p θ) := by
    have HT : Tendsto (fun n => R (p θ) + w (ψ n)) atTop (𝓝 (R (p θ))) := by
      simpa using (tendsto_const_nhds.add hW)
    exact le_of_tendsto_of_tendsto' hRT HT (fun n => hpen (ψ n))
  have HE := HF.antisymm (hpMin θ x)
  exact hpU θ x HE (HR.antisymm (hpR θ x HE))

end CondGeoVerif
end CGSource66

-- CGDualMeasurable
section CGSource67


open MeasureTheory ProbabilityTheory Set Metric TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_dual_midsubeq {r : ℕ} {η : ℝ} {D : Vec r → Bool} (hD : Measurable D)
    (a b : ℝ × Vec r) :
    dualObj η D ((a.1+b.1)/2) ((1/2:ℝ) • (a.2+b.2)) ≤
      (dualObj η D a.1 a.2 + dualObj η D b.1 b.2)/2 := by
  let c (z : Vec r) := max (ind (D z)-a.1-⟪a.2,z⟫) 0
  let d (z : Vec r) := max (ind (D z)-b.1-⟪b.2,z⟫) 0
  let e (z : Vec r) := max (ind (D z)-(a.1+b.1)/2-⟪((1/2:ℝ) • (a.2+b.2)),z⟫) 0
  have hc : Integrable c (gauss r) := cg_protocol_dual_hinge_integrable hD a.1 a.2
  have hd : Integrable d (gauss r) := cg_protocol_dual_hinge_integrable hD b.1 b.2
  have he : Integrable e (gauss r) := cg_protocol_dual_hinge_integrable hD _ _
  have H : (∫ z, e z ∂(gauss r)) ≤ ∫ z, (c z+d z)/2 ∂(gauss r) := by
    apply integral_mono he ((hc.add hd).div_const 2)
    intro z
    dsimp [e,c,d]
    rw [real_inner_smul_left,inner_add_left]
    apply max_le
    · linarith only [le_max_left (ind (D z)-a.1-⟪a.2,z⟫) 0,
        le_max_left (ind (D z)-b.1-⟪b.2,z⟫) 0]
    · positivity
  rw [integral_div,integral_add hc hd] at H
  change η*((a.1+b.1)/2)+(∫ z,e z ∂(gauss r)) ≤
    ((η*a.1+∫ z,c z ∂(gauss r))+(η*b.1+∫ z,d z ∂(gauss r)))/2
  linarith

noncomputable def cgDualPreference {r : ℕ} (p : ℝ × Vec r) : ℝ := p.1^2 + ‖p.2‖^2

theorem cg_protocol_dual_prefer_mid {r : ℕ} (a b : ℝ × Vec r) :
    cgDualPreference ((a.1+b.1)/2,(1/2:ℝ) • (a.2+b.2)) +
      cgDualPreference (a-b)/4 = (cgDualPreference a + cgDualPreference b)/2 := by
  unfold cgDualPreference
  simp only [Prod.fst_sub,Prod.snd_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (by norm_num : (0:ℝ)≤1/2),mul_pow]
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring

theorem cg_protocol_dual_compact_mid {r : ℕ} {a b : ℝ × Vec r}
    (ha : a ∈ cgDualCompact r) (hb : b ∈ cgDualCompact r) :
    ((a.1+b.1)/2,(1/2:ℝ) • (a.2+b.2)) ∈ cgDualCompact r := by
  have hc : Convex ℝ (cgDualCompact r) := (convex_Icc 0 1).prod (convex_closedBall 0 4)
  have H := hc ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2+1/2=1)
  have E : ((a.1+b.1)/2,(1/2:ℝ) • (a.2+b.2)) = (1/2:ℝ) • a + (1/2:ℝ) • b := by
    apply Prod.ext
    · change (a.1+b.1)/2 = (1/2:ℝ)*a.1+(1/2:ℝ)*b.1
      ring
    · change (1/2:ℝ) • (a.2+b.2) = (1/2:ℝ) • a.2 + (1/2:ℝ) • b.2
      rw [smul_add]
  rwa [E]

set_option maxHeartbeats 850000 in
theorem cg_protocol_dual_pref {r : ℕ} {η : ℝ} {D : Vec r → Bool} (hD : Measurable D) :
    ∃ p : cgDualCompact r,
      (∀ x : cgDualCompact r, dualObj η D p.val.1 p.val.2 ≤ dualObj η D x.val.1 x.val.2) ∧
      (∀ x : cgDualCompact r, dualObj η D x.val.1 x.val.2 = dualObj η D p.val.1 p.val.2 →
        cgDualPreference p.val ≤ cgDualPreference x.val) ∧
      ∀ x : cgDualCompact r, dualObj η D x.val.1 x.val.2 = dualObj η D p.val.1 p.val.2 →
        cgDualPreference x.val = cgDualPreference p.val → x = p := by
  let f (z : ℝ × Vec r) := dualObj η D z.1 z.2
  let K := cgDualCompact r
  have hK := cg_protocol_dual_compact_isCompact r
  obtain ⟨p,hp,hpmin⟩ := hK.exists_isMinOn (cg_protocol_dual_compact_ne r) (cg_protocol_dual_continuous_on hD)
  let T := K ∩ f ⁻¹' {f p}
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have Hclosed : IsClosed {x : K | f x.val = f p} :=
    isClosed_eq (continuousOn_iff_continuous_restrict.mp (cg_protocol_dual_continuous_on hD)) continuous_const
  have hc : IsCompact T := by
    have H := Hclosed.isCompact.image (continuous_subtype_val : Continuous (Subtype.val : K → ℝ × Vec r))
    convert H using 1
    ext x
    constructor
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
  have hr : Continuous (cgDualPreference (r:=r)) :=
    (continuous_fst.pow 2).add (continuous_snd.norm.pow 2)
  obtain ⟨q,hq,hqmin⟩ := hc.exists_isMinOn (show T.Nonempty from ⟨p,hp,rfl⟩) hr.continuousOn
  have hEq : f q = f p := hq.2
  refine ⟨⟨q,hq.1⟩,fun x => ?_,fun x hx => ?_,fun x hx hrx => ?_⟩
  · have H := hpmin x.property
    change f q ≤ f x.val
    rwa [hEq]
  · have H : x.val ∈ T := ⟨x.property,hx.trans hEq⟩
    exact hqmin H
  · let mid := ((x.val.1+q.1)/2,(1/2:ℝ) • (x.val.2+q.2))
    have hm : mid ∈ K := cg_protocol_dual_compact_mid x.property hq.1
    have H := cg_protocol_dual_midsubeq (η:=η) hD x.val q
    change f mid ≤ (f x.val+f q)/2 at H
    change f x.val = f q at hx
    rw [hx,hEq] at H
    have hEqMid : f mid = f p := le_antisymm (by linarith) (hpmin hm)
    have hB := hqmin (show mid ∈ T from ⟨hm,hEqMid⟩)
    change cgDualPreference q ≤ cgDualPreference mid at hB
    have E := cg_protocol_dual_prefer_mid x.val q
    change cgDualPreference mid + cgDualPreference (x.val-q)/4 = _ at E
    rw [hrx] at E
    change cgDualPreference mid + cgDualPreference (x.val-q)/4 = (cgDualPreference q+cgDualPreference q)/2 at E
    have H0 : cgDualPreference (x.val-q) ≤ 0 := by linarith
    have hs0 : x.val.1-q.1=0 := by
      dsimp [cgDualPreference] at H0
      nlinarith [sq_nonneg ‖x.val.2-q.2‖,sq_nonneg (x.val.1-q.1)]
    have hs1 : ‖x.val.2-q.2‖=0 := by
      dsimp [cgDualPreference] at H0
      nlinarith [sq_nonneg ‖x.val.2-q.2‖,sq_nonneg (x.val.1-q.1),norm_nonneg (x.val.2-q.2)]
    exact Subtype.ext (Prod.ext (sub_eq_zero.mp hs0) (sub_eq_zero.mp (norm_eq_zero.mp hs1)))

theorem cg_protocol_dual_section_measurable {Θ : Type} [MeasurableSpace Θ] {r : ℕ} {η : ℝ}
    (D : Θ → Vec r → Bool) (hD : Measurable (fun p : Θ × Vec r => D p.1 p.2)) (p : ℝ × Vec r) :
    Measurable (fun θ => dualObj η (D θ) p.1 p.2) := by
  have H : Measurable (fun q : Θ × Vec r => max (ind (D q.1 q.2)-p.1-⟪p.2,q.2⟫) 0) :=
    (((cg_ind_measurable.comp hD).sub_const p.1).sub
      ((innerSL ℝ p.2).continuous.measurable.comp measurable_snd)).max measurable_const
  exact measurable_const.add (H.stronglyMeasurable.integral_prod_right' (ν := gauss r)).measurable

theorem cg_protocol_measurable_dual_min {Θ : Type} [MeasurableSpace Θ] {r : ℕ} {η : ℝ}
    (h0 : 0 < η) (h1 : η < 1 / 2)
    (D : Θ → Vec r → Bool) (hD : Measurable (fun p : Θ × Vec r => D p.1 p.2)) :
    ∃ (α : Θ → ℝ) (γ : Θ → Vec r), Measurable α ∧ Measurable γ ∧
      ∀ θ, IsDualMin η (D θ) (α θ) (γ θ) := by
  have hsec (θ : Θ) : Measurable (D θ) := hD.comp (measurable_const.prodMk measurable_id)
  let K := cgDualCompact r
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (cg_protocol_dual_compact_isCompact r)
  letI : Nonempty K := (cg_protocol_dual_compact_ne r).to_subtype
  let f (θ : Θ) (p : K) := dualObj η (D θ) p.val.1 p.val.2
  let R (p : K) := cgDualPreference p.val
  have hct (θ : Θ) : Continuous (f θ) :=
    continuousOn_iff_continuous_restrict.mp (cg_protocol_dual_continuous_on (hsec θ))
  have hr0 (p : K) : 0 ≤ R p := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hr : Continuous R :=
    ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)).comp continuous_subtype_val
  obtain ⟨a,ha,hA⟩ := cg_protocol_measurable_preferred_min f hct
    (fun p => cg_protocol_dual_section_measurable D hD p.val) R hr hr0
    (fun θ => cg_protocol_dual_pref (η:=η) (hsec θ))
  refine ⟨fun θ => (a θ).val.1,fun θ => (a θ).val.2,
    measurable_fst.comp (measurable_subtype_coe.comp ha),
    measurable_snd.comp (measurable_subtype_coe.comp ha),?_⟩
  intro θ x y
  obtain ⟨q,hq,hval⟩ := cg_protocol_dual_compact_dominates (hsec θ) h0 h1 x y
  exact (hA θ ⟨q,hq⟩).trans hval

end CondGeoVerif
end CGSource67

-- CGMassAllocation
section CGSource68

open MeasureTheory Set

namespace CondGeoVerif

section SplitIntegral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem cg_two_level_integral {A : Set X} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (a b : ℝ) :
    (∫ x, (if x ∈ A then a else b) ∂μ) = μ.real A * a + (1 - μ.real A) * b := by
  have heq : (fun x => if x ∈ A then a else b) =
      A.indicator (fun _ => a) + Aᶜ.indicator (fun _ => b) := by
    funext x
    by_cases h : x ∈ A <;> simp [h, Set.indicator_apply]
  have hc : μ.real Aᶜ = 1 - μ.real A := by
    have H := measureReal_add_measureReal_compl (μ := μ) hA
    have Huniv : μ.real Set.univ = 1 := by simp
    linarith
  rw [heq]
  change (∫ x, A.indicator (fun _ => a) x + Aᶜ.indicator (fun _ => b) x ∂μ) = _
  rw [integral_add ((integrable_const a).indicator hA)
          ((integrable_const b).indicator hA.compl),
      integral_indicator_const a hA, integral_indicator_const b hA.compl, hc]
  rfl

end SplitIntegral

theorem cg_mass_allocation_value {r : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {D : Vec r → Bool} (hD : Measurable D) :
    Mprog 0 η D = min η ((gauss r {z | D z = true}).toReal) := by
  classical
  let A : Set (Vec r) := {z | D z = true}
  let m := (gauss r).real A
  have hA : MeasurableSet A := hD (measurableSet_singleton true)
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hm1 : m ≤ 1 := by
    calc
      m ≤ (gauss r).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
  have hInd : (fun z => ind (D z)) = A.indicator (fun _ => (1 : ℝ)) := by
    funext z
    cases h : D z <;> simp [A, ind, h, Set.indicator_apply]
  have hIndInt : (∫ z, ind (D z) ∂(gauss r)) = m := by
    rw [hInd, integral_indicator_const 1 hA]
    simp [m]
  have hIndIntegrable : Integrable (fun z => ind (D z)) (gauss r) := by
    rw [hInd]
    exact (integrable_const 1).indicator hA
  have hupper (e : Vec r → ℝ) (he : e ∈ errorAllocs 0 η r) :
      cgObj D e ≤ min η m := by
    apply le_min
    · have h := integral_mono (cg_bounded_obj_integrable he.1 he.2.1 hD)
        (cg_bounded_alloc_integrable he.1 he.2.1) (fun z =>
          mul_le_of_le_one_right (he.2.1 z).1 (cg_ind_bounds _).2)
      exact h.trans_eq he.2.2.1
    · have h := integral_mono (cg_bounded_obj_integrable he.1 he.2.1 hD)
        hIndIntegrable (fun z => mul_le_of_le_one_left (cg_ind_bounds _).1 (he.2.1 z).2)
      exact h.trans_eq hIndInt
  have hw (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
      (hmass : m * a + (1 - m) * b = η) :
      m * a ≤ Mprog 0 η D := by
    let e : Vec r → ℝ := fun z => if z ∈ A then a else b
    have hme : Measurable e := measurable_const.ite hA measurable_const
    have hbe : ∀ z, 0 ≤ e z ∧ e z ≤ 1 := by
      intro z
      by_cases Hz : z ∈ A <;> simp [e, Hz, ha, hb]
    have he : e ∈ errorAllocs 0 η r := by
      refine ⟨hme, hbe, ?_, ?_⟩
      · exact (cg_two_level_integral (μ := gauss r) hA a b).trans hmass
      · intro h
        exact ((by decide : (0 : Fin 2) ≠ 1) h).elim
    have ho : (fun z => e z * ind (D z)) = A.indicator (fun _ => a) := by
      funext z
      rw [congrFun hInd z]
      by_cases Hz : z ∈ A <;> simp [e, Hz, Set.indicator_apply]
    have hh : cgObj D e = m * a := by
      unfold cgObj
      rw [ho, integral_indicator_const a hA]
      rfl
    change m * a ≤ sSup (cgObj D '' errorAllocs 0 η r)
    exact le_csSup (cg_Mprog_bdd 0 η hD) ⟨e, he, hh⟩
  change Mprog 0 η D = min η m
  apply le_antisymm
  · change sSup (cgObj D '' errorAllocs 0 η r) ≤ _
    refine csSup_le (Set.Nonempty.image _ ⟨fun _ => η, cg_const_alloc 0 hη0.le hη1.le⟩) ?_
    rintro _ ⟨e, he, rfl⟩
    exact hupper e he
  · by_cases h : η ≤ m
    · have hm : 0 < m := hη0.trans_le h
      rw [min_eq_left h]
      have heq : m * (η / m) = η := by field_simp
      have hh := hw (η / m) 0 ⟨div_nonneg hη0.le hm.le, (div_le_one hm).mpr h⟩
        (by norm_num) (by rw [heq, mul_zero, add_zero])
      simpa only [heq] using hh
    · have hm : 0 < 1 - m := by linarith
      rw [min_eq_right (le_of_not_ge h)]
      have heq : (1 - m) * ((η - m) / (1 - m)) = η - m := by field_simp
      have hh := hw 1 ((η - m) / (1 - m)) (by norm_num)
        ⟨div_nonneg (by linarith) hm.le, (div_le_one hm).mpr (by linarith)⟩ (by rw [mul_one, heq]; ring)
      simpa using hh

end CondGeoVerif

end CGSource68

-- CGDualMassMeasurable
section CGSource69


open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_dual_zero_zero {r : ℕ} (η : ℝ) {D : Vec r → Bool} (hD : Measurable D) :
    dualObj η D 0 0 = (gauss r {z | D z = true}).toReal := by
  let S : Set (Vec r) := {z | D z = true}
  have HS : MeasurableSet S := hD (measurableSet_singleton true)
  have E (z : Vec r) : max (ind (D z)-0-⟪(0:Vec r),z⟫) 0 = S.indicator (fun _ => (1:ℝ)) z := by
    rw [inner_zero_left,sub_zero,sub_zero,max_eq_left (cg_ind_bounds _).1]
    cases h : D z <;> simp [h,S,ind]
  unfold dualObj
  simp_rw [mul_zero,zero_add,E]
  rw [integral_indicator HS,setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem cg_protocol_mass_weak_dual {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 ≤ η) (h1 : η ≤ 1) (α : ℝ) :
    Mprog 0 η D ≤ dualObj η D α 0 := by
  have hne := Set.Nonempty.image (cgObj D) (show (errorAllocs 0 η r).Nonempty from
    ⟨_,cg_const_alloc 0 h0 h1⟩)
  change sSup (cgObj D '' errorAllocs 0 η r) ≤ _
  apply csSup_le hne
  rintro _ ⟨e,he,rfl⟩
  have H := (cg_protocol_dual_variational hD η α 0).1 e he.1 he.2.1
  unfold cgDualAffine at H
  simp only [inner_zero_left,mul_zero,integral_zero,he.2.2.1,sub_self,add_zero,sub_zero] at H
  exact H

theorem cg_protocol_mass_dual_family {Θ : Type} [MeasurableSpace Θ] {r : ℕ} {η : ℝ}
    (h0 : 0 < η) (h1 : η < 1 / 2)
    (D : Θ → Vec r → Bool) (hD : Measurable (fun q : Θ × Vec r => D q.1 q.2)) :
    ∃ α : Θ → ℝ, Measurable α ∧ ∀ θ, α θ ∈ ({0, 1} : Set ℝ) ∧
      (∀ a : ℝ, dualObj η (D θ) (α θ) 0 ≤ dualObj η (D θ) a 0) ∧
      Mprog 0 η (D θ) = dualObj η (D θ) (α θ) 0 := by
  classical
  let p (θ : Θ) := (gauss r {z | D θ z = true}).toReal
  have hp : Measurable p :=
    ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (hD (measurableSet_singleton true)))
  let α (θ : Θ) : ℝ := if η ≤ p θ then 1 else 0
  have hα : Measurable α :=
    Measurable.ite (measurableSet_le measurable_const hp) measurable_const measurable_const
  refine ⟨α,hα,?_⟩
  intro θ
  have hs : Measurable (D θ) := hD.comp (measurable_const.prodMk measurable_id)
  have H := cg_mass_allocation_value h0 (by linarith) hs
  have E : Mprog 0 η (D θ) = dualObj η (D θ) (α θ) 0 := by
    change Mprog 0 η (D θ) = min η (p θ) at H
    rw [H]
    by_cases h : η ≤ p θ
    · simp [α,h,min_eq_left h,cg_protocol_dual_one_zero]
    · have h' : p θ ≤ η := le_of_not_ge h
      rw [min_eq_right h',show α θ=0 from if_neg h,cg_protocol_dual_zero_zero η hs]
  refine ⟨?_,fun a => ?_,E⟩
  · by_cases h : η ≤ p θ <;> simp [α,h]
  · rw [← E]
    exact cg_protocol_mass_weak_dual hs h0.le (by linarith) a

end CondGeoVerif
end CGSource69

-- CGProtocolAllocation
section CGSource70

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace CondGeoVerif

theorem cg_protocol_obj_le_add_dist {k : ℕ} (D : Vec k → Bool) (hD : Measurable D)
    (e a : Vec k → ℝ) (he : Measurable e) (ha : Measurable a)
    (heB : ∀ z, 0 ≤ e z ∧ e z ≤ 1) (haB : ∀ z, 0 ≤ a z ∧ a z ≤ 1) :
    cgObj D e ≤ cgObj D a +
      dist ((cg_bounded_alloc_integrable he heB).toL1 e)
        ((cg_bounded_alloc_integrable ha haB).toL1 a) := by
  let eL := (cg_bounded_alloc_integrable he heB).toL1 e
  let aL := (cg_bounded_alloc_integrable ha haB).toL1 a
  change cgObj D e ≤ cgObj D a + dist eL aL
  have H : dist eL aL = ∫ z, |e z - a z| ∂(gauss k) := by
    rw [dist_edist, show edist eL aL = ∫⁻ z, edist (e z) (a z) ∂(gauss k) from
      Integrable.edist_toL1_toL1 e a _ _]
    change (∫⁻ z, edist (e z) (a z) ∂(gauss k)).toReal = ∫ z, |(e-a) z| ∂(gauss k)
    simp_rw [← Real.norm_eq_abs]
    rw [integral_norm_eq_lintegral_enorm ((cg_bounded_alloc_integrable he heB).sub
      (cg_bounded_alloc_integrable ha haB)).aestronglyMeasurable]
    simp only [Pi.sub_apply, edist_eq_enorm_sub]
  rw [H]
  apply sub_le_iff_le_add'.mp
  unfold cgObj
  rw [← integral_sub (cg_bounded_obj_integrable he heB hD) (cg_bounded_obj_integrable ha haB hD)]
  apply integral_mono ((cg_bounded_obj_integrable he heB hD).sub (cg_bounded_obj_integrable ha haB hD))
    (((cg_bounded_alloc_integrable he heB).sub (cg_bounded_alloc_integrable ha haB)).abs)
  intro x
  change e x * ind (D x) - a x * ind (D x) ≤ |e x - a x|
  rw [← sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_abs_self (e x - a x)) (cg_ind_bounds _).1).trans
    (mul_le_of_le_one_right (abs_nonneg _) (cg_ind_bounds _).2)

set_option maxHeartbeats 850000 in
theorem cg_protocol_alloc_countable {k : ℕ} (j : Fin 2) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∃ a : ℕ → Vec k → ℝ, (∀ l, a l ∈ errorAllocs j η k) ∧
      ∀ (D : Vec k → Bool), Measurable D → Mprog j η D = ⨆ l, cgObj D (a l) := by
  classical
  let F := errorAllocs j η k
  let T (a : F) : Vec k →₁[gauss k] ℝ := (cg_bounded_alloc_integrable a.2.1 a.2.2.1).toL1 a.1
  let R := Set.range T
  let t₀ : F := ⟨fun _ => η, cg_const_alloc j h0 h1⟩
  letI : Nonempty R := ⟨⟨T t₀,⟨t₀,rfl⟩⟩⟩
  letI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  letI : SecondCountableTopology (Vec k →₁[gauss k] ℝ) := Lp.SecondCountableTopology
  let p := denseSeq R
  let s (l : ℕ) : F := Classical.choose (p l).property
  have hs (l) : T (s l) = (p l).val := Classical.choose_spec (p l).property
  let a (l : ℕ) := (s l).val
  refine ⟨a,(fun l => (s l).property),?_⟩
  intro D hD
  have B : BddAbove (range (fun l => cgObj D (a l))) :=
    ⟨1,fun _ ⟨l,hl⟩ => hl ▸ (cg_obj_range (s l).2.1 (s l).2.2.1 hD).2⟩
  apply le_antisymm
  · have hNon : (cgObj D '' F).Nonempty := ⟨cgObj D t₀,⟨t₀,t₀.property,rfl⟩⟩
    change sSup (cgObj D '' F) ≤ _
    apply csSup_le hNon
    rintro _ ⟨v,hv,rfl⟩
    let x : F := ⟨v,hv⟩
    by_contra! h
    let y : R := ⟨T x,⟨x,rfl⟩⟩
    let r := cgObj D v - ⨆ l, cgObj D (a l)
    have hr : r > 0 := sub_pos.mpr h
    obtain ⟨l,hl⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq R) y r hr
    change dist (T x) (p l).val < r at hl
    rw [← hs l] at hl
    have H := cg_protocol_obj_le_add_dist D hD v (a l) hv.1 (s l).2.1 hv.2.1 (s l).2.2.1
    change cgObj D v ≤ cgObj D (a l) + dist (T x) (T (s l)) at H
    have H' := le_ciSup B l
    dsimp [r] at hl
    linarith
  · apply ciSup_le
    intro l
    exact le_csSup (cg_Mprog_bdd j η hD) ⟨a l,(s l).property,rfl⟩

set_option maxHeartbeats 850000 in
theorem cg_protocol_measurable_alloc {k : ℕ} (j : Fin 2) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (D : Vec k → Vec k → Bool) (hD : Measurable (fun z : Vec k × Vec k => D z.1 z.2))
    (ξ : ℝ) (hξ : 0 < ξ) :
    (∃ e : Vec k → Vec k → ℝ, Measurable (fun p : Vec k × Vec k => e p.1 p.2) ∧
      ∀ u, e u ∈ errorAllocs j η k ∧
        Mprog j η (D u) - ξ ≤ ∫ z, e u z * ind (D u z) ∂(gauss k)) ∧
    Measurable (fun u => Mprog j η (D u)) := by
  classical
  obtain ⟨a,ha,haSup⟩ := cg_protocol_alloc_countable j h0 h1 (k := k)
  let score (l : ℕ) (u : Vec k) := cgObj (D u) (a l)
  have hp (l : ℕ) : Measurable (score l) := by
    have H : Measurable (fun p : Vec k × Vec k => a l p.2 * ind (D p.1 p.2)) :=
      ((ha l).1.comp measurable_snd).mul (cg_ind_measurable.comp hD)
    exact (H.stronglyMeasurable.integral_prod_right' (ν := gauss k)).measurable
  have hm (u : Vec k) : Mprog j η (D u) = ⨆ l, score l u :=
    haSup _ (hD.comp (measurable_const.prodMk measurable_id))
  have hm' : Measurable (fun u => Mprog j η (D u)) := by
    simp_rw [hm]
    exact Measurable.iSup hp
  let good (u : Vec k) (l : ℕ) : Prop := Mprog j η (D u) - ξ < score l u
  have hex (u : Vec k) : ∃ l, good u l := by
    dsimp [good]
    rw [hm]
    by_contra! H
    have h := ciSup_le H
    linarith
  let ix (u : Vec k) := Nat.find (hex u)
  have hix : Measurable ix :=
    measurable_find hex (fun l => measurableSet_lt (hm'.sub_const ξ) (hp l))
  let e (u z : Vec k) := a (ix u) z
  refine ⟨⟨e,?_,fun u => ⟨ha (ix u),(Nat.find_spec (hex u)).le⟩⟩,hm'⟩
  have hfun : Measurable (fun p : ℕ × Vec k => a p.1 p.2) :=
    measurable_from_prod_countable_right (fun l => (ha l).1)
  exact hfun.comp ((hix.comp measurable_fst).prodMk measurable_snd)

end CondGeoVerif
end CGSource70

-- CGProtocolAllocationGeneral
section CGSource71


open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace CondGeoVerif

set_option maxHeartbeats 850000 in
theorem cg_protocol_measurable_alloc_general {Θ : Type} [MeasurableSpace Θ] {k : ℕ} (j : Fin 2) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (D : Θ → Vec k → Bool) (hD : Measurable (fun z : Θ × Vec k => D z.1 z.2))
    (ξ : ℝ) (hξ : 0 < ξ) :
    (∃ e : Θ → Vec k → ℝ, Measurable (fun p : Θ × Vec k => e p.1 p.2) ∧
      ∀ u, e u ∈ errorAllocs j η k ∧
        Mprog j η (D u) - ξ ≤ ∫ z, e u z * ind (D u z) ∂(gauss k)) ∧
    Measurable (fun u => Mprog j η (D u)) := by
  classical
  obtain ⟨a,ha,haSup⟩ := cg_protocol_alloc_countable j h0 h1 (k := k)
  let score (l : ℕ) (u : Θ) := cgObj (D u) (a l)
  have hp (l : ℕ) : Measurable (score l) := by
    have H : Measurable (fun p : Θ × Vec k => a l p.2 * ind (D p.1 p.2)) :=
      ((ha l).1.comp measurable_snd).mul (cg_ind_measurable.comp hD)
    exact (H.stronglyMeasurable.integral_prod_right' (ν := gauss k)).measurable
  have hm (u : Θ) : Mprog j η (D u) = ⨆ l, score l u :=
    haSup _ (hD.comp (measurable_const.prodMk measurable_id))
  have hm' : Measurable (fun u => Mprog j η (D u)) := by
    simp_rw [hm]
    exact Measurable.iSup hp
  let good (u : Θ) (l : ℕ) : Prop := Mprog j η (D u) - ξ < score l u
  have hex (u : Θ) : ∃ l, good u l := by
    dsimp [good]
    rw [hm]
    by_contra! H
    have h := ciSup_le H
    linarith
  let ix (u : Θ) := Nat.find (hex u)
  have hix : Measurable ix :=
    measurable_find hex (fun l => measurableSet_lt (hm'.sub_const ξ) (hp l))
  let e (u : Θ) (z : Vec k) := a (ix u) z
  refine ⟨⟨e,?_,fun u => ⟨ha (ix u),(Nat.find_spec (hex u)).le⟩⟩,hm'⟩
  have hfun : Measurable (fun p : ℕ × Vec k => a p.1 p.2) :=
    measurable_from_prod_countable_right (fun l => (ha l).1)
  exact hfun.comp ((hix.comp measurable_fst).prodMk measurable_snd)


end CondGeoVerif
end CGSource71

-- CGEnvelopeBasic
section CGSource72

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_split_disagreement {m k r : ℕ} (h : k ≤ m)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ)
    (f g : Vec k → Bool) (t : Vec k) (s : Vec m) (z : Vec r) :
    let V := coordFrame m k
    let Q := 1-V*Vᵀ
    let A := Vᵀ*C
    condDisagree f g C R (matVec V t + matVec Q s) z =
    decide (g (matVec Aᵀ t + (matVec (Q*C)ᵀ s + matVec Rᵀ z)) ≠ f t) := by
  intro V Q A
  have hV : Vᵀ*V = 1 := cg_corr_coord_stiefel h
  have hQ : Qᵀ = Q ∧ Q*Q = Q ∧ Vᵀ*Q = 0 := cg_protocol_coord_projector h
  have hT : anchorCoords k (matVec V t + matVec Q s) = t := by
    change matVec Vᵀ (matVec V t + matVec Q s) = t
    rw [cg_protocol_matVec_add,cg_matVec_mul,cg_matVec_mul,hV,hQ.2.2,cg_protocol_matVec_zero_matrix,add_zero]
    simp [matVec]
  have hC : matVec Cᵀ (matVec V t + matVec Q s) =
      matVec Aᵀ t + matVec (Q*C)ᵀ s := by
    unfold A
    rw [cg_protocol_matVec_add,cg_matVec_mul,cg_matVec_mul,Matrix.transpose_mul,
      Matrix.transpose_mul,Matrix.transpose_transpose,hQ.1]
  unfold condDisagree
  rw [hT,hC,add_assoc]

noncomputable def cgSectionScore {n : ℕ} (η : ℝ) (D : Vec n → Bool) :=
  2 * Mprog 1 η D - ∫ z, ind (D z) ∂gauss n

theorem cg_protocol_score_eq {n : ℕ} (η : ℝ) {D : Vec n → Bool} (hD : Measurable D) :
    cgSectionScore η D = 2 * Mprog 1 η D - (gauss n {z | D z = true}).toReal := by
  have he : (fun z => ind (D z)) = ({z | D z = true} : Set (Vec n)).indicator (fun _ => (1:ℝ)) := by
    funext z
    cases t : D z <;> simp [ind,t]
  have hs : MeasurableSet {z : Vec n | D z = true} := hD (measurableSet_singleton true)
  unfold cgSectionScore
  rw [he,integral_indicator_const 1 hs]
  simp [Measure.real]

theorem cg_protocol_score_integrable {U : Type*} [MeasurableSpace U] {μ : Measure U}
    [IsFiniteMeasure μ] {r : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (D : U → Vec r → Bool)
    (hD : Measurable (fun p : U × Vec r => D p.1 p.2)) :
    Integrable (fun u => cgSectionScore η (D u)) μ := by
  have hmD (u : U) : Measurable (D u) := by
    have H : Measurable (fun z : Vec r => (u,z)) := measurable_const.prodMk measurable_id
    exact hD.comp H
  have H := cg_Mprog_param_measurable 1 h0 h1 D hD
  have hM : Integrable (fun u => Mprog 1 η (D u)) μ := by
    apply Integrable.of_bound H.aestronglyMeasurable 1
    filter_upwards [] with u
    have hm := cg_Mprog_bounds 1 h0 h1 (hmD u)
    rw [Real.norm_eq_abs,abs_of_nonneg hm.1]
    exact hm.2
  have hsm := (cg_ind_measurable.comp hD).stronglyMeasurable.integral_prod_right' (ν:=gauss r)
  have hI : Integrable (fun u => ∫ z, ind (D u z) ∂gauss r) μ := by
    apply Integrable.of_bound hsm.aestronglyMeasurable 1
    filter_upwards [] with u
    change ‖∫ z, ind (D u z) ∂gauss r‖ ≤ 1
    have hi := cg_bounded_alloc_integrable (cg_ind_measurable.comp (hmD u))
      (fun z => cg_ind_bounds (D u z))
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun z => (cg_ind_bounds _).1))]
    simpa using integral_mono hi (integrable_const (1:ℝ) (μ:=gauss r)) (fun z => (cg_ind_bounds (D u z)).2)
  exact (hM.const_mul 2).sub hI


end CondGeoVerif
end CGSource72

-- CGEnvelopeScoreFubini
section CGSource73

open MeasureTheory ProbabilityTheory Set

namespace CondGeoVerif

theorem cg_protocol_split_score_le {m r k : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (D : Vec m → Vec r → Bool) (Dc : Vec k → Bool)
    (hD : Measurable (fun p : Vec m × Vec r => D p.1 p.2))
    (hM : (∫ s,Mprog 1 η (D s) ∂gauss m) ≤ Mprog 1 η Dc)
    (hA : (∫ p,ind (D p.1 p.2) ∂((gauss m).prod (gauss r))) = ∫ z,ind (Dc z) ∂gauss k) :
    (∫ s,cgSectionScore η (D s) ∂gauss m) ≤ cgSectionScore η Dc := by
  let I (p : Vec m × Vec r) := ind (D p.1 p.2)
  have Im : Measurable I := cg_ind_measurable.comp hD
  have intI : Integrable I ((gauss m).prod (gauss r)) := by
    refine Integrable.of_bound Im.aestronglyMeasurable 1 ?_
    filter_upwards [] with p
    have H := cg_ind_bounds (D p.1 p.2)
    change |ind (D p.1 p.2)| ≤ 1
    rw [abs_of_nonneg H.1]
    exact H.2
  have hDu (s : Vec m) : Measurable (D s) := by
    have T : Measurable (fun z : Vec r => (s,z)) := measurable_const.prodMk measurable_id
    exact hD.comp T
  have intM : Integrable (fun s => Mprog 1 η (D s)) (gauss m) :=
    cg_bounded_alloc_integrable (cg_Mprog_param_measurable 1 h0 h1 D hD)
      (fun s => cg_Mprog_bounds 1 h0 h1 (hDu s))
  have hs := integral_sub (intM.const_mul 2) intI.integral_prod_left
  change (∫ s,cgSectionScore η (D s) ∂gauss m) =
    (∫ s,2*Mprog 1 η (D s) ∂gauss m) - (∫ s,(∫ z,I (s,z) ∂gauss r) ∂gauss m) at hs
  rw [hs,integral_const_mul,← integral_prod I intI]
  change _ ≤ 2*Mprog 1 η Dc - ∫ z,ind (Dc z) ∂gauss k
  change (∫ p, I p ∂((gauss m).prod (gauss r))) = _ at hA
  rw [hA]
  linarith only [hM]

theorem cg_protocol_integrate_score_transfer {m r k : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (D : Vec m → Vec r → Bool) (Dc : Vec k → Vec k → Bool)
    (hD : Measurable (fun p : Vec m × Vec r => D p.1 p.2))
    (hDc : Measurable (fun p : Vec k × Vec k => Dc p.1 p.2))
    (re : Vec k × Vec m → Vec m) (hre : Measurable re)
    (hlaw : ((gauss k).prod (gauss m)).map re = gauss m)
    (hpoint : ∀ t, (∫ s,cgSectionScore η (D (re (t,s))) ∂gauss m) ≤ cgSectionScore η (Dc t)) :
    (∫ u,cgSectionScore η (D u) ∂gauss m) ≤ ∫ t,cgSectionScore η (Dc t) ∂gauss k := by
  let II (u : Vec m) := cgSectionScore η (D u)
  have hI : Integrable II (gauss m) := cg_protocol_score_integrable h0 h1 D hD
  have hIm : Integrable II (((gauss k).prod (gauss m)).map re) := hlaw.symm ▸ hI
  have hProd : Integrable (fun p => II (re p)) ((gauss k).prod (gauss m)) :=
    hIm.comp_measurable hre
  calc
    _ = ∫ u,II u ∂(((gauss k).prod (gauss m)).map re) :=
      congrArg (fun μ : Measure (Vec m) => ∫ u,II u ∂μ) hlaw.symm
    _ = ∫ p,II (re p) ∂((gauss k).prod (gauss m)) :=
      integral_map hre.aemeasurable hIm.aestronglyMeasurable
    _ = ∫ t,(∫ s,II (re (t,s)) ∂gauss m) ∂gauss k :=
      integral_prod (fun p => II (re p)) hProd
    _ ≤ _ := integral_mono hProd.integral_prod_left
      (cg_protocol_score_integrable h0 h1 Dc hDc) hpoint

end CondGeoVerif

end CGSource73

-- CGEnvelopePoint
section CGSource74

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_lift_sect_gram {m r k : ℕ} (h : k ≤ m)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ) (hCR : Cᵀ*C+Rᵀ*R=1) :
    let V := coordFrame m k
    let Q := 1-V*Vᵀ
    let A := Vᵀ*C
    let L := cgStackRows V (0 : Matrix (Fin r) (Fin k) ℝ)
    let S := sqrtGram A
    L ∈ stiefel (m+r) k ∧ IsContraction A ∧
      (L*S)ᵀ*(L*S) = (cgStackRows (Q*C) R)ᵀ*(cgStackRows (Q*C) R) := by
  intro V Q A L S
  have hV : Vᵀ*V=1 := cg_corr_coord_stiefel h
  have hL : L ∈ stiefel (m+r) k := by
    change Lᵀ*L=1
    unfold L
    rw [cg_protocol_stack_gram,Matrix.transpose_zero,Matrix.zero_mul,add_zero,hV]
  have hLA : L*S = cgStackRows (V*S) (0 : Matrix (Fin r) (Fin k) ℝ) := by
    unfold L
    ext i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp [cgStackRows,Matrix.mul_apply]
    · simp [cgStackRows,Matrix.mul_apply]
  have hCA : IsContraction A ∧ (cgStackRows (Q*C) R)ᵀ*(cgStackRows (Q*C) R) =
      (cgStackRows (V*S) (0 : Matrix (Fin r) (Fin k) ℝ))ᵀ*
        (cgStackRows (V*S) (0 : Matrix (Fin r) (Fin k) ℝ)) := cg_protocol_stack_canonical h C R hCR
  exact ⟨hL,hCA.1,by rw [hLA,← hCA.2]⟩

theorem cg_protocol_shift_disagree_measurable {k : ℕ}
    (f g : Vec k → Bool) (hg : Measurable g) (x t : Vec k) :
    Measurable (fun w : Vec k => decide (g (x+w) ≠ f t)) := by
  have M : Measurable (fun w : Vec k => g (x+w)) :=
    hg.comp ((continuous_const : Continuous (fun _ : Vec k => x)).add continuous_id).measurable
  let A : Set (Vec k) := {w | g (x+w) ≠ f t}
  have J : MeasurableSet A := (measurableSet_eq_fun M measurable_const).compl
  have E : (fun w : Vec k => decide (g (x+w) ≠ f t)) =
      (fun w : Vec k => if w ∈ A then true else false) := by
    funext w
    by_cases hw : g (x+w) ≠ f t <;> simp [A,hw]
  rw [E]
  exact Measurable.ite J measurable_const measurable_const

set_option backward.isDefEq.respectTransparency false in
theorem cg_protocol_split_recon_measurable {m k r : ℕ}
    (V : Matrix (Fin m) (Fin k) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ)
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g) (t : Vec k) :
    Measurable (fun p : Vec m × Vec r =>
      condDisagree f g C R (matVec V t + matVec Q p.1) p.2) := by
  let L : Vec m × Vec r → Vec m := fun p => matVec Q p.1
  let T : Vec m × Vec r → Vec m × Vec r := fun p => (matVec V t + L p,p.2)
  have hc : Continuous L := (cg_matVec_continuous Q).comp
    (continuous_fst : Continuous (Prod.fst : Vec m × Vec r → Vec m))
  have hTc : Continuous T :=
    (continuous_const.add hc).prodMk (continuous_snd : Continuous (Prod.snd : Vec m × Vec r → Vec r))
  have hm : Measurable (fun p : Vec m × Vec r => condDisagree f g C R p.1 p.2) :=
    cg_protocol_disagree_measurable hf hg C R
  change Measurable ((fun p : Vec m × Vec r => condDisagree f g C R p.1 p.2) ∘ T)
  exact hm.comp hTc.measurable

theorem cg_protocol_lift_point_moments {m k r : ℕ} (h : k ≤ m) {η : ℝ}
    (h0 : 0 < η) (h1 : η < 1 / 2)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ)
    (hCR : Cᵀ*C+Rᵀ*R=1) (f g : Vec k → Bool) (hg : Measurable g) (t : Vec k) :
    let V := coordFrame m k
    let Q := 1-V*Vᵀ
    let D (s : Vec m) := condDisagree f g C R (matVec V t + matVec Q s)
    let Dc := Dfga f g (Vᵀ*C) t
    ((∫ s,Mprog 1 η (D s) ∂gauss m) ≤ Mprog 1 η Dc) ∧
    ((∫ p,ind (D p.1 p.2) ∂((gauss m).prod (gauss r))) = ∫ z,ind (Dc z) ∂gauss k) := by
  intro V Q D Dc
  let A := Vᵀ*C
  let L : Matrix (Fin (m+r)) (Fin k) ℝ := cgStackRows V (0 : Matrix (Fin r) (Fin k) ℝ)
  let S := sqrtGram A
  let E (w : Vec k) := decide (g (matVec Aᵀ t + w) ≠ f t)
  have hE : Measurable E := cg_protocol_shift_disagree_measurable f g hg (matVec Aᵀ t) t
  have H : L ∈ stiefel (m+r) k ∧ IsContraction A ∧
      (L*S)ᵀ*(L*S) = (cgStackRows (Q*C) R)ᵀ*(cgStackRows (Q*C) R) :=
    cg_protocol_lift_sect_gram h C R hCR
  let D₀ (s : Vec m) (z : Vec r) := E (matVec (Q*C)ᵀ s + matVec Rᵀ z)
  let Dc₀ (z : Vec k) := E (matVec Sᵀ z)
  have hd : D = D₀ := funext (fun s => funext (fun z =>
    cg_protocol_split_disagreement h C R f g t s z))
  have hct : Dc = Dc₀ := by
    funext z
    change decide (g (matVec Aᵀ t + matVec (sqrtGram A) z) ≠ f t) =
      decide (g (matVec Aᵀ t + matVec (sqrtGram A)ᵀ z) ≠ f t)
    rw [cg_sqrtGram_symm]
  rw [hd,hct]
  exact cg_protocol_lift_section_compare h0 h1 (Q*C) R L H.1 S H.2.2 E hE

theorem cg_protocol_lift_point_score {m k r : ℕ} (h : k ≤ m) {η : ℝ}
    (h0 : 0 < η) (h1 : η < 1 / 2)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ)
    (hCR : Cᵀ*C+Rᵀ*R=1) (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g) (t : Vec k) :
    let V := coordFrame m k
    let Q := 1-V*Vᵀ
    let D (s : Vec m) := condDisagree f g C R (matVec V t + matVec Q s)
    let Dc := Dfga f g (Vᵀ*C) t
    (∫ s,cgSectionScore η (D s) ∂gauss m) ≤ cgSectionScore η Dc := by
  intro V Q D Dc
  have hD : Measurable (fun p : Vec m × Vec r => D p.1 p.2) :=
    cg_protocol_split_recon_measurable V Q C R f g hf hg t
  have Hh : ((∫ s,Mprog 1 η (D s) ∂gauss m) ≤ Mprog 1 η Dc) ∧
    ((∫ p,ind (D p.1 p.2) ∂((gauss m).prod (gauss r))) = ∫ z,ind (Dc z) ∂gauss k) :=
    cg_protocol_lift_point_moments h h0 h1 C R hCR f g hg t
  exact cg_protocol_split_score_le h0.le (by linarith) D Dc hD Hh.1 Hh.2

end CondGeoVerif

end CGSource74

-- CGEnvelopeCompare
section CGSource75

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_revealed_reconstruct_measurable {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (fun p : Vec k × Vec m => matVec V p.1 + matVec Q p.2) := by
  have H1 : Continuous (fun p : Vec k × Vec m => matVec V p.1) :=
    (cg_matVec_continuous V).comp continuous_fst
  have H2 : Continuous (fun p : Vec k × Vec m => matVec Q p.2) :=
    (cg_matVec_continuous Q).comp continuous_snd
  exact (H1.add H2).measurable

theorem cg_protocol_liftEnvelope_score_eq {m k r : ℕ} (η : ℝ)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ)
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g) :
    liftEnvelope η f g C R = ∫ u,cgSectionScore η (condDisagree f g C R u) ∂gauss m := by
  unfold liftEnvelope
  apply integral_congr_ae
  filter_upwards [] with u
  have H : Measurable (fun z : Vec r => (u,z)) := measurable_const.prodMk measurable_id
  exact (cg_protocol_score_eq η ((cg_protocol_disagree_measurable hf hg C R).comp H)).symm

theorem cg_protocol_Jprog_score_eq {k : ℕ} (η : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g) :
    Jprog 1 f g A η = ∫ u,cgSectionScore η (Dfga f g A u) ∂gauss k := by
  unfold Jprog
  apply integral_congr_ae
  filter_upwards [] with u
  have H : Measurable (fun z : Vec k => (u,z)) := measurable_const.prodMk measurable_id
  exact (cg_protocol_score_eq η ((cg_Dfga_joint f g hf hg A).comp H)).symm

set_option maxHeartbeats 600000 in
theorem cg_protocol_liftEnvelope_le_Jprog {m k r : ℕ} (h : k ≤ m)
    {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ)
    (hCR : Cᵀ*C + Rᵀ*R = 1) {f g : Vec k → Bool} (hf : Measurable f) (hg : Measurable g) :
    let A := (coordFrame m k)ᵀ * C
    IsContraction A ∧ liftEnvelope η f g C R ≤ Jprog 1 f g A η := by
  intro A
  let V := coordFrame m k
  let Q := 1-V*Vᵀ
  let D := condDisagree f g C R
  let Dc := Dfga f g A
  let re (p : Vec k × Vec m) := matVec V p.1 + matVec Q p.2
  have hCA : IsContraction A := (cg_protocol_lift_sect_gram h C R hCR).2.1
  refine ⟨hCA,?_⟩
  rw [cg_protocol_liftEnvelope_score_eq η C R f g hf hg,cg_protocol_Jprog_score_eq η A f g hf hg]
  have hD : Measurable (fun p : Vec m × Vec r => D p.1 p.2) :=
    cg_protocol_disagree_measurable hf hg C R
  have hDc : Measurable (fun p : Vec k × Vec k => Dc p.1 p.2) := cg_Dfga_joint f g hf hg A
  have hre : Measurable re := cg_protocol_revealed_reconstruct_measurable V Q
  have hlaw : ((gauss k).prod (gauss m)).map re = gauss m := cg_protocol_revealed_reconstruct h
  have hpoint (t : Vec k) :
      (∫ s,cgSectionScore η (D (re (t,s))) ∂gauss m) ≤ cgSectionScore η (Dc t) :=
    cg_protocol_lift_point_score h h0 h1 C R hCR f g hf hg t
  exact cg_protocol_integrate_score_transfer h0.le (by linarith) D Dc hD hDc re hre hlaw hpoint

end CondGeoVerif

end CGSource75

open MeasureTheory ProbabilityTheory Set Metric CondGeoVerif ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
set_option autoImplicit false
set_option maxHeartbeats 1300000 in
theorem solution {d m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmd : m ≤ d) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1 / 2) (f : Vec k → Bool) (hf : Measurable f) (P : Matrix (Fin d) (Fin m) ℝ)
    (hP : P ∈ stiefel d m) (C : Matrix (Fin m) (Fin k) ℝ)
    (R : Matrix (Fin (min k (d - m))) (Fin k) ℝ) (hCR : Cᵀ * C + Rᵀ * R = 1)
    (α : Vec m → ℝ) (γ : Vec m → Vec (min k (d - m))) (hα : Measurable α) (hγ : Measurable γ)
    (hdual : ∀ u, IsDualMin η (condDisagree f f C R u) (α u) (γ u)) :
    liftEnvelope η f f C R ≤ Jprog 1 f f ((coordFrame m k)ᵀ * C) η ∧
    ((∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A → Jprog 1 f f A η ≤ 0) →
      ∀ μ : ProbabilityMeasure (Vec d × Bool), GaussMarginal (μ : Measure (Vec d × Bool)) →
        ∀ N ∈ stiefel d (min k (d - m)), Pᵀ * N = 0 →
          risk (μ : Measure (Vec d × Bool)) (frameRule f (P * coordFrame m k)) -
              risk (μ : Measure (Vec d × Bool))
                (fun x => f (matVec Cᵀ (revealed P x) + matVec Rᵀ (matVec Nᵀ (resid P x))))
            ≤ 2 * scalarStat (μ : Measure (Vec d × Bool)) η f P α +
              2 * Real.sqrt k * frob (vecStat (μ : Measure (Vec d × Bool)) f P γ)) := by
  let r := min k (d-m)
  have T := cg_protocol_liftEnvelope_le_Jprog hkm hη0 hη1 C R hCR hf hf
  refine ⟨T.2,?_⟩
  intro hJ μ hμ N hN hPN
  have E : liftEnvelope η f f C R ≤ 0 := T.2.trans
    (hJ ((coordFrame m k)ᵀ*C) T.1)
  have H := cg_protocol_joint_lift_with_envelope (μ : Measure (Vec d × Bool))
    hμ P N hP hN hPN C R hf hf hη0 hη1 α γ hα hγ hdual
  have Hpred : (fun x => f (matVec Cᵀ (revealed P x) + matVec Rᵀ (matVec Nᵀ (resid P x)))) =
      frameRule f (P*C+N*R) := by
    funext x
    unfold frameRule revealed
    rw [cg_protocol_resid_project P N hPN,Matrix.transpose_add,cg_protocol_matVec_add_matrix,
      Matrix.transpose_mul,Matrix.transpose_mul,cg_matVec_mul,cg_matVec_mul]
  rw [Hpred]
  have rr : Real.sqrt r ≤ Real.sqrt k :=
    Real.sqrt_le_sqrt (by exact_mod_cast min_le_left k (d-m))
  have J := mul_le_mul_of_nonneg_right rr
    (Real.sqrt_nonneg (∑ i, ∑ j, (vecStat (μ : Measure (Vec d × Bool)) f P γ) i j ^ 2))
  change Real.sqrt r * frob (vecStat (μ : Measure (Vec d × Bool)) f P γ) ≤
    Real.sqrt k * frob (vecStat (μ : Measure (Vec d × Bool)) f P γ) at J
  linarith only [H,E,J]
#print axioms solution
