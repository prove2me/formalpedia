-- Prove2me | solution 1 for CondGeoVerif.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T13:21:49.553291+00:00
-- url     : https://prove2.me/submissions/ab1c04d3-241e-411d-b88d-9f564ce141d4

import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Definitions.hex_63.hex_95.Def_CondGeoVerif_risk
import Definitions.hex_b5.hex_74.Def_CondGeoVerif_Jprog
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Definitions.hex_1c.hex_a2.Def_CondGeoVerif_hiddenErr
import Definitions.hex_02.hex_26.Def_CondGeoVerif_IsRotInvStiefelLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_e6.hex_c0.Def_CondGeoVerif_projClass
import Mathlib.Analysis.InnerProductSpace.Adjoint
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
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Definitions.hex_99.hex_08.Def_CondGeoVerif_IVerifier
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Definitions.hex_23.hex_60.Def_CondGeoVerif_liftEnvelope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Theorems.hex_bc.hex_9b.Thm_CondGeoVerif_eq_A_1
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_6a.hex_fa.Def_CondGeoVerif_OneMsgVerifier
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.LinearAlgebra.Matrix.Basis
import Theorems.hex_94.hex_3f.Thm_CondGeoVerif_norm_test
import Theorems.hex_68.hex_d6.Thm_CondGeoVerif_lemma_A_2
import Definitions.hex_36.hex_36.Def_CondGeoVerif_Mprog
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Theorems.hex_f1.hex_1c.Thm_CondGeoVerif_eq_A_2
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_b2.hex_e5.Def_CondGeoVerif_GaussTotallyBounded
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Theorems.hex_0f.hex_2d.Thm_CondGeoVerif_theorem_A_5_lower

set_option linter.all false
-- CGAllocationCore
section CGSource0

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
end CGSource0

-- CGLabelLaw
section CGSource1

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

end CGSource1

-- CGLabelDensity
section CGSource2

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

end CGSource2

-- CGNormalizedAlloc
section CGSource3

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

end CGSource3

-- CGLikelihoodAlgebra
section CGSource4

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

end CGSource4

-- CGLikelihoodRatio
section CGSource5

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

end CGSource5

-- CGLikelihoodKernel
section CGSource6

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

end CGSource6

-- CGGaussianFrame
section CGSource7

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

end CGSource7

-- CGHiddenBlocks
section CGSource8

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

end CGSource8

-- CGHiddenFrame
section CGSource9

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

end CGSource9

-- CGGaussianCovariance
section CGSource10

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

end CGSource10

-- CGFrameCorrelation
section CGSource11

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

end CGSource11

-- CGChaosOrthogonality
section CGSource12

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


end CGSource12

-- CGChaosBoundary
section CGSource13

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


end CGSource13

-- CGFrameKernel
section CGSource14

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

end CGSource14

-- CGDensityProducts
section CGSource15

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

end CGSource15

-- CGDensityMixture
section CGSource16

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

end CGSource16

-- CGTVChi
section CGSource17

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

end CGSource17

-- CGMixtureReal
section CGSource18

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
end CGSource18

-- CGExactMixture
section CGSource19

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
end CGSource19

-- CGFrameMoments
section CGSource20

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

end CGSource20

-- CGVolumetricNet
section CGSource21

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

end CGSource21

-- CGFrameNet
section CGSource22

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

end CGSource22

-- CGHaarGaussian
section CGSource23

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

end CGSource23

-- CGHaarRotation
section CGSource24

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

end CGSource24

-- CGHaarScalarExp
section CGSource25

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
  have hD' : (0:ℝ)< D := by exact_mod_cast hD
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

end CGSource25

-- CGHaarAverage
section CGSource26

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

end CGSource26

-- CGExactHaar
section CGSource27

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
  have hD' : (0:ℝ)< D := by exact_mod_cast hD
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


end CGSource27

-- CGChaosLink
section CGSource28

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

end CGSource28

-- CGOverlapBounds
section CGSource29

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

end CGSource29

-- CGExactKernelReduction
section CGSource30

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


end CGSource30

-- CGExactIndistinguishability
section CGSource31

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
end CGSource31

-- CGProtocolTV
section CGSource32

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
end CGSource32

-- CGProtocolMeasurable
section CGSource33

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
end CGSource33

-- CGProtocolHoldout
section CGSource34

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
  have hnR : (0:ℝ)< n := by exact_mod_cast hn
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
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)< 24)] at H
  simpa only [one_div] using H

end CondGeoVerif

end CGSource34

-- CGProtocolSeparation
section CGSource35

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
end CGSource35

-- CGProtocolHoldoutReduction
section CGSource36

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
end CGSource36

-- CGSequentialFresh
section CGSource37

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CondGeoVerif
universe u

def cgHistory (Ω X : Type u) : ℕ → Type u
  | 0 => Ω
  | t+1 => cgHistory Ω X t × X

instance cgHistoryMeasurableSpace (Ω X : Type u) [MeasurableSpace Ω] [MeasurableSpace X] :
    (t : ℕ) → MeasurableSpace (cgHistory Ω X t)
  | 0 => inferInstanceAs (MeasurableSpace Ω)
  | t+1 => @Prod.instMeasurableSpace _ _ (cgHistoryMeasurableSpace Ω X t) ‹MeasurableSpace X›

noncomputable def cgHistoryLaw {Ω X : Type u} [MeasurableSpace Ω] [MeasurableSpace X]
    (M : Measure Ω) (P : Measure X) : (t : ℕ) → Measure (cgHistory Ω X t)
  | 0 => M
  | t+1 => (cgHistoryLaw M P t).prod P

instance cgHistoryLawProbability {Ω X : Type u} [MeasurableSpace Ω] [MeasurableSpace X]
    (M : Measure Ω) (P : Measure X) [IsProbabilityMeasure M] [IsProbabilityMeasure P] :
    (t : ℕ) → IsProbabilityMeasure (cgHistoryLaw M P t)
  | 0 => ‹IsProbabilityMeasure M›
  | t+1 => by
    haveI := cgHistoryLawProbability M P t
    change IsProbabilityMeasure ((cgHistoryLaw M P t).prod P)
    infer_instance

def cgHistoryBad {Ω X : Type u} (Bad₀ : Set Ω)
    (Bad : (t : ℕ) → Set (cgHistory Ω X t × X)) : (t : ℕ) → Set (cgHistory Ω X t)
  | 0 => Bad₀
  | t+1 => (cgHistoryBad Bad₀ Bad t ×ˢ univ) ∪ Bad t

theorem cg_protocol_history_bad_measurable {Ω X : Type u} [MeasurableSpace Ω] [MeasurableSpace X]
    (Bad₀ : Set Ω) (h0 : MeasurableSet Bad₀)
    (Bad : (t : ℕ) → Set (cgHistory Ω X t × X))
    (hB : ∀ t,MeasurableSet (Bad t)) :
    ∀ t,MeasurableSet (cgHistoryBad Bad₀ Bad t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => exact (ih.prod MeasurableSet.univ).union (hB t)

theorem cg_protocol_history_bad_measure {Ω X : Type u} [MeasurableSpace Ω] [MeasurableSpace X]
    (M : Measure Ω) (P : Measure X) [IsProbabilityMeasure M] [IsProbabilityMeasure P]
    (Bad₀ : Set Ω) (Bad : (t : ℕ) → Set (cgHistory Ω X t × X))
    (hB : ∀ t,MeasurableSet (Bad t))
    (α β : ℝ≥0∞) (ha : M Bad₀ ≤ α)
    (hb : ∀ (t : ℕ) (u : cgHistory Ω X t), P (Prod.mk u ⁻¹' Bad t) ≤ β) :
    ∀ t, cgHistoryLaw M P t (cgHistoryBad Bad₀ Bad t) ≤ α + t*β := by
  intro t
  induction t with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact ha
  | succ t ih =>
    let R := cgHistoryLaw M P t
    let A := cgHistoryBad Bad₀ Bad t
    have HR : (R.prod P) (A ×ˢ (univ : Set X)) ≤ α + t*β := by
      rw [Measure.prod_prod,measure_univ,mul_one]
      exact ih
    have HB : (R.prod P) (Bad t) ≤ β :=
      cg_protocol_sections_upper R P (hB t) β (hb t)
    change (R.prod P) ((A ×ˢ univ) ∪ Bad t) ≤ _
    refine (measure_union_le _ _).trans ((add_le_add HR HB).trans_eq ?_)
    push_cast
    rw [add_mul,one_mul,add_assoc]

end CondGeoVerif
end CGSource37

-- CGHistoryPrefix
section CGSource38

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CondGeoVerif
universe u

def cgHistoryDrop {Ω X : Type u} (j : ℕ) :
    (n : ℕ) → cgHistory Ω X (j+n) → cgHistory Ω X j
  | 0 => id
  | n+1 => fun w => cgHistoryDrop j n w.1

theorem cg_protocol_history_drop_measurable {Ω X : Type u} [MeasurableSpace Ω] [MeasurableSpace X]
    (j n : ℕ) : Measurable (cgHistoryDrop (Ω:=Ω) (X:=X) j n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact ih.comp measurable_fst

def cgHistoryPrefix {Ω X : Type u} {j : ℕ} :
    {T : ℕ} → j ≤ T → cgHistory Ω X T → cgHistory Ω X j
  | 0, h => cast (congrArg (cgHistory Ω X) (by omega : 0=j))
  | T+1, h => fun w =>
    if he : j=T+1 then cast (congrArg (cgHistory Ω X) he.symm) w
    else cgHistoryPrefix (show j≤ T by omega) w.1

theorem cg_protocol_history_cast_measurable {Ω X : Type u} [MeasurableSpace Ω] [MeasurableSpace X]
    {j T : ℕ} (h : j=T) :
    Measurable (cast (congrArg (cgHistory Ω X) h)) := by
  subst T
  exact measurable_id

theorem cg_protocol_history_prefix_measurable {Ω X : Type u} [MeasurableSpace Ω] [MeasurableSpace X]
    {j T : ℕ} (h : j ≤ T) :
    Measurable (cgHistoryPrefix (Ω:=Ω) (X:=X) h) := by
  induction T with
  | zero => exact cg_protocol_history_cast_measurable (by omega : 0=j)
  | succ T ih =>
    by_cases he : j=T+1
    · simpa only [cgHistoryPrefix,dif_pos he] using
        cg_protocol_history_cast_measurable (Ω:=Ω) (X:=X) he.symm
    · have h' : j≤ T := by omega
      have hF : Measurable (fun w : cgHistory Ω X (T+1) => w.1) := by
        exact measurable_fst
      have E : cgHistoryPrefix (Ω:=Ω) (X:=X) h =
          (fun w : cgHistory Ω X (T+1) => cgHistoryPrefix h' w.1) := by
        funext w
        simp only [cgHistoryPrefix,dif_neg he]
      rw [E]
      exact (ih h').comp hF

theorem cg_protocol_history_prefix_last {Ω X : Type u} {T : ℕ} (w : cgHistory Ω X T) :
    cgHistoryPrefix (le_refl T) w = w := by
  cases T <;> simp [cgHistoryPrefix]

theorem cg_protocol_history_prefix_succ {Ω X : Type u} {j T : ℕ} (h : j ≤ T)
    (w : cgHistory Ω X (T+1)) :
    cgHistoryPrefix (h.trans (Nat.le_succ T)) w =
      cgHistoryPrefix h w.1 := by
  simp only [cgHistoryPrefix,dif_neg (show j≠T+1 by omega)]

theorem cg_protocol_history_prefix_trans {Ω X : Type u} {a b T : ℕ} (h₁ : a≤ b) (h₂ : b≤ T)
    (w : cgHistory Ω X T) :
    cgHistoryPrefix h₁ (cgHistoryPrefix h₂ w) = cgHistoryPrefix (h₁.trans h₂) w := by
  induction T generalizing b with
  | zero =>
    have H : b=0 := by omega
    subst b
    rw [cg_protocol_history_prefix_last]
  | succ T ih =>
    by_cases h : b≤ T
    · have h' : a≤ T := h₁.trans h
      rw [show cgHistoryPrefix h₂ w = cgHistoryPrefix h w.1 from cg_protocol_history_prefix_succ h w]
      rw [show cgHistoryPrefix (h₁.trans h₂) w = cgHistoryPrefix h' w.1 from
        cg_protocol_history_prefix_succ h' w]
      exact ih h₁ h w.1
    · have H : b=T+1 := by omega
      subst b
      rw [cg_protocol_history_prefix_last]

theorem cg_protocol_history_good_prefix {Ω X : Type u} (Bad₀ : Set Ω)
    (Bad : (t : ℕ) → Set (cgHistory Ω X t × X))
    {j T : ℕ} (h : j ≤ T) (w : cgHistory Ω X T)
    (hw : w ∉ cgHistoryBad Bad₀ Bad T) :
    cgHistoryPrefix h w ∉ cgHistoryBad Bad₀ Bad j := by
  induction T with
  | zero =>
    have hj : j=0 := by omega
    subst j
    rwa [cg_protocol_history_prefix_last]
  | succ T ih =>
    by_cases h' : j ≤ T
    · have hp : w.1 ∉ cgHistoryBad Bad₀ Bad T := by
        intro H
        exact hw (Or.inl ⟨H,Set.mem_univ _⟩)
      change cgHistoryPrefix (h'.trans (Nat.le_succ T)) w ∉ _
      rw [cg_protocol_history_prefix_succ]
      exact ih h' w.1 hp
    · have H : j=T+1 := by omega
      subst j
      rwa [cg_protocol_history_prefix_last]

end CondGeoVerif
end CGSource38

-- CGLiftGeometry
section CGSource39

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
end CGSource39

-- CGStackGeometry
section CGSource40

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

end CGSource40

-- CGResidualGaussianLaw
section CGSource41

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_stiefel_residual_algebra {d m : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (hP : P ∈ stiefel d m) :
    let Q := 1-P*Pᵀ
    Qᵀ = Q ∧ Q*Q = Q ∧ Pᵀ*Q = 0 := by
  intro Q
  have H : Pᵀ*P=1 := hP
  have hsym : Qᵀ=Q := by simp [Q,Matrix.transpose_mul]
  have hzero : Pᵀ*Q=0 := by
    unfold Q
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,H,Matrix.one_mul,sub_self]
  refine ⟨hsym,?_,hzero⟩
  have HPQ : (P*Pᵀ)*Q=0 := by rw [Matrix.mul_assoc,hzero,Matrix.mul_zero]
  change (1-P*Pᵀ)*Q=Q
  rw [Matrix.sub_mul,Matrix.one_mul,HPQ,sub_zero]

theorem cg_protocol_stiefel_gauss_reconstruct {d m : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (hP : P ∈ stiefel d m) :
    let Q := 1-P*Pᵀ
    (((gauss m).prod (gauss d)).map (fun p => matVec P p.1 + matVec Q p.2)) = gauss d := by
  intro Q
  have H : Qᵀ = Q ∧ Q*Q=Q ∧ Pᵀ*Q=0 := cg_protocol_stiefel_residual_algebra P hP
  let W := cgStackRows Pᵀ Q
  have hW : W ∈ stiefel (m+d) d := by
    change Wᵀ*W=1
    rw [cg_protocol_stack_gram,Matrix.transpose_transpose,H.1,H.2.1]
    change P*Pᵀ + (1-P*Pᵀ)=1
    abel
  have hm : Measurable (fun p : Vec m × Vec d => matVec P p.1 + matVec Q p.2) :=
    ((cg_matVec_continuous P).measurable.comp measurable_fst).add
      ((cg_matVec_continuous Q).measurable.comp measurable_snd)
  rw [← cg_gauss_split_blocks m d,Measure.map_map hm
    (cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable)]
  have heq : (fun p : Vec m × Vec d => matVec P p.1 + matVec Q p.2) ∘
    (fun z : Vec (m+d) => (splitU z,splitZ z)) = matVec Wᵀ := by
    funext z
    have Hval := (cg_protocol_stack_value Pᵀ Q z).symm
    simpa [W,Matrix.transpose_transpose,H.1] using Hval
  rw [heq,cg_gauss_frame_map hW]

theorem cg_protocol_residual_gauss_joint {d m : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (hP : P ∈ stiefel d m) :
    let Q := 1-P*Pᵀ
    (gauss d).map (fun x => (revealed P x,resid P x)) =
      (gauss m).prod ((gauss d).map (matVec Q)) := by
  intro Q
  let R (p : Vec m × Vec d) := matVec P p.1 + matVec Q p.2
  let F (x : Vec d) := (revealed P x,resid P x)
  have H : Qᵀ = Q ∧ Q*Q=Q ∧ Pᵀ*Q=0 := cg_protocol_stiefel_residual_algebra P hP
  have hPP : Pᵀ*P=1 := hP
  have Rc1 : Continuous (fun p : Vec m × Vec d => matVec P p.1) :=
    (cg_matVec_continuous P).comp continuous_fst
  have Rc2 : Continuous (fun p : Vec m × Vec d => matVec Q p.2) :=
    (cg_matVec_continuous Q).comp continuous_snd
  have hR : Measurable R := (Rc1.add Rc2).measurable
  have Fc : Continuous (fun x : Vec d => x - matVec P (matVec Pᵀ x)) :=
    continuous_id.sub ((cg_matVec_continuous P).comp (cg_matVec_continuous Pᵀ))
  have hF : Measurable F := ((cg_matVec_continuous Pᵀ).prodMk Fc).measurable
  have hRlaw : ((gauss m).prod (gauss d)).map R = gauss d := cg_protocol_stiefel_gauss_reconstruct P hP
  have hE : F ∘ R = Prod.map (id : Vec m → Vec m) (matVec Q) := by
    funext p
    have H1 : matVec Pᵀ (R p) = p.1 := by
      unfold R
      rw [cg_protocol_matVec_add,cg_matVec_mul,cg_matVec_mul,hPP,H.2.2,
        cg_protocol_matVec_zero_matrix,add_zero]
      simp [matVec]
    apply Prod.ext H1
    change R p - matVec P (matVec Pᵀ (R p)) = matVec Q p.2
    rw [H1]
    unfold R
    abel
  change (gauss d).map F = _
  calc
    _ = (((gauss m).prod (gauss d)).map R).map F :=
      congrArg (fun μ : Measure (Vec d) => μ.map F) hRlaw.symm
    _ = ((gauss m).prod (gauss d)).map (F ∘ R) := Measure.map_map hF hR
    _ = _ := by
      rw [hE,← Measure.map_prod_map _ _ measurable_id (cg_matVec_continuous Q).measurable,
        Measure.map_id]

end CondGeoVerif

end CGSource41

-- CGResidualMatrixContraction
section CGSource42

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_matrix_action_frob {d r : ℕ} (M : Matrix (Fin d) (Fin r) ℝ) (x : Vec r) :
    ‖matVec M x‖ ≤ frob M * ‖x‖ := by
  let B := ∑ i,∑ j,(M i j)^2
  have hb : 0 ≤ B := by unfold B; positivity
  have H (i : Fin d) : (matVec M x i)^2 ≤ (∑ j,(M i j)^2)*(∑ j,(x j)^2) := by
    change (∑ j,M i j*x j)^2 ≤ _
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have K : ‖matVec M x‖^2 ≤ B*‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change (∑ i,(matVec M x i)^2) ≤ (∑ i,∑ j,(M i j)^2)*(∑ j,(x j)^2)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => H i)
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold frob; positivity)).mp
  change _ ≤ (Real.sqrt B * ‖x‖)^2
  rwa [mul_pow,Real.sq_sqrt hb]

theorem cg_protocol_symm_idempotent_contraction {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (hs : Qᵀ=Q) (hi : Q*Q=Q) (x : Vec d) : ‖matVec Q x‖ ≤ ‖x‖ := by
  have E : ‖matVec Q x‖^2 = ⟪x,matVec Q x⟫ := by
    rw [← real_inner_self_eq_norm_sq,cg_matVec_adjoint,hs,cg_matVec_mul,hi]
  have H := real_inner_le_norm x (matVec Q x)
  rw [← E] at H
  by_cases h : ‖matVec Q x‖ = 0
  · rw [h]; exact norm_nonneg _
  · apply (le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)))
    simpa [pow_two] using H

theorem cg_protocol_residual_test_direction_bound {d m r : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (hP : P ∈ stiefel d m) (M : Matrix (Fin d) (Fin r) ℝ) (hM : frob M ≤ 1) (γ : Vec r) :
    ‖matVec (1-P*Pᵀ) (matVec M γ)‖ ≤ ‖γ‖ := by
  have H := cg_protocol_stiefel_residual_algebra P hP
  apply (cg_protocol_symm_idempotent_contraction _ H.1 H.2.1 _).trans
  exact (cg_protocol_matrix_action_frob M γ).trans
    (mul_le_of_le_one_left (norm_nonneg _) hM)

end CondGeoVerif

end CGSource42

-- CGResidualDirectionWitness
section CGSource43

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped RealInnerProductSpace Matrix

namespace CondGeoVerif

noncomputable def cgMatrixColumn {d r : ℕ} (W : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) : Vec d :=
  WithLp.toLp 2 (fun i => W i j)

theorem cg_protocol_matrix_column_squares {d r : ℕ} (W : Matrix (Fin d) (Fin r) ℝ) :
    frob W ^ 2 = ∑ j,‖cgMatrixColumn W j‖^2 := by
  unfold frob
  have h : 0 ≤ ∑ i : Fin d,∑ j : Fin r,W i j ^ 2 := by positivity
  rw [Real.sq_sqrt h]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_comm

theorem cg_protocol_matrix_column_witness {d r : ℕ} (W : Matrix (Fin d) (Fin r) ℝ)
    (hr : 0 < r) :
    ∃ j : Fin r, frob W ≤ Real.sqrt r*‖cgMatrixColumn W j‖ := by
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun j => ‖cgMatrixColumn W j‖) Finset.univ_nonempty
  refine ⟨j,?_⟩
  have M (i : Fin r) : ‖cgMatrixColumn W i‖^2 ≤ ‖cgMatrixColumn W j‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hj i (Finset.mem_univ _)) 2
  apply (sq_le_sq₀ (by unfold frob; positivity) (by positivity)).mp
  rw [cg_protocol_matrix_column_squares,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Fin r,‖cgMatrixColumn W j‖^2 := Finset.sum_le_sum (fun i _ => M i)
    _ = _ := by simp

theorem cg_protocol_matrix_column_augmentation {d m r : ℕ}
    (P : Matrix (Fin d) (Fin m) ℝ) (W : Matrix (Fin d) (Fin r) ℝ) (hr : 0 < r)
    (horth : Pᵀ*W=0) (hW : 0 < frob W) :
    ∃ (j : Fin r) (v : Vec d), ‖v‖=1 ∧ matVec Pᵀ v=0 ∧
      frob W ≤ Real.sqrt r*⟪v,cgMatrixColumn W j⟫ := by
  obtain ⟨j,hj⟩ := cg_protocol_matrix_column_witness W hr
  let c := cgMatrixColumn W j
  have hc : 0 < ‖c‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) ?_
    intro h
    change frob W ≤ Real.sqrt r * ‖c‖ at hj
    rw [← h,mul_zero] at hj
    exact hW.not_ge hj
  let v : Vec d := ‖c‖⁻¹ • c
  have hn : ‖v‖=1 := by
    simp [v,norm_smul,abs_of_nonneg (inv_nonneg.mpr hc.le),hc.ne']
  have ho : matVec Pᵀ v=0 := by
    ext i
    change (∑ a,(Pᵀ) i a * (‖c‖⁻¹ * W a j)) = 0
    have H := congr_fun (congr_fun horth i) j
    rw [Matrix.mul_apply,Matrix.zero_apply] at H
    calc
      _ = ‖c‖⁻¹ * (∑ a,(Pᵀ) i a * W a j) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [H,mul_zero]
  have hi : ⟪v,c⟫ = ‖c‖ := by
    simp only [v,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [hc.ne']
    <;> ring
  exact ⟨j,v,hn,ho,hi.symm ▸ hj⟩

theorem cg_protocol_matrix_column_le {d r : ℕ} (W : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) :
    ‖cgMatrixColumn W j‖ ≤ frob W := by
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold frob; positivity)).mp
  rw [cg_protocol_matrix_column_squares]
  exact Finset.single_le_sum (f:=fun i => ‖cgMatrixColumn W i‖^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ _)

theorem cg_protocol_matrix_column_estimation {d r : ℕ} (A W : Matrix (Fin d) (Fin r) ℝ)
    (j : Fin r) (v : Vec d) (hv : ‖v‖ ≤ 1) :
    ⟪v,cgMatrixColumn A j⟫ - frob (A-W) ≤ ⟪v,cgMatrixColumn W j⟫ := by
  have E : cgMatrixColumn (A-W) j = cgMatrixColumn A j - cgMatrixColumn W j := by
    ext i
    rfl
  have H := real_inner_le_norm v (cgMatrixColumn (A-W) j)
  have K : ‖v‖*‖cgMatrixColumn (A-W) j‖ ≤ frob (A-W) :=
    (mul_le_of_le_one_left (norm_nonneg _) hv).trans (cg_protocol_matrix_column_le _ _)
  rw [E,inner_sub_right] at H
  rw [E] at K
  linarith only [H,K]

theorem cg_protocol_matrix_stable_augmentation {d m r : ℕ}
    (P : Matrix (Fin d) (Fin m) ℝ) (A W : Matrix (Fin d) (Fin r) ℝ)
    (hr : 0 < r) (horth : Pᵀ*A=0) (hA : 0 < frob A) :
    ∃ (j : Fin r) (v : Vec d), ‖v‖=1 ∧ matVec Pᵀ v=0 ∧
      frob A / Real.sqrt r - frob (A-W) ≤ ⟪v,cgMatrixColumn W j⟫ := by
  obtain ⟨j,v,hn,hv,h⟩ := cg_protocol_matrix_column_augmentation P A hr horth hA
  have hp : 0 < Real.sqrt (r:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hr)
  have H : frob A / Real.sqrt r ≤ ⟪v,cgMatrixColumn A j⟫ :=
    (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact h)
  refine ⟨j,v,hn,hv,?_⟩
  exact (sub_le_sub_right H _).trans (cg_protocol_matrix_column_estimation A W j v hn.le)

theorem cg_protocol_matrix_observation_orthogonal {d m k r : ℕ}
    (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m)
    (f : Vec k → Bool) (γ : Vec m → Vec r) (s : Vec d × Bool) :
    Pᵀ*matObs f P γ s = 0 := by
  have hPP : Pᵀ*P=1 := hP
  have H : matVec Pᵀ (resid P s.1)=0 := by
    unfold resid
    rw [cg_protocol_matVec_sub,cg_matVec_mul,hPP]
    simp [matVec,Matrix.one_mulVec]
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  have HC := congrArg (fun z : Vec m => z i) H
  change (∑ a,(Pᵀ) i a * resid P s.1 a)=0 at HC
  simp only [matObs]
  calc
    _ = (∑ a,(Pᵀ) i a*resid P s.1 a)*γ (revealed P s.1) j*errInd f P s := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [HC,zero_mul,zero_mul]

theorem cg_protocol_matrix_empirical_orthogonal {d m k r n : ℕ}
    (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m)
    (f : Vec k → Bool) (γ : Vec m → Vec r) (s : Fin n → Vec d × Bool) :
    Pᵀ*((1/(n:ℝ)) • ∑ i,matObs f P γ (s i)) = 0 := by
  rw [Matrix.mul_smul,Matrix.mul_sum]
  simp [cg_protocol_matrix_observation_orthogonal P hP]

end CondGeoVerif


end CGSource43

-- CGDenseAllocation
section CGSource44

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
end CGSource44

-- CGSelection
section CGSource45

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
end CGSource45

-- CGFiniteArgmin
section CGSource46

open Set MeasureTheory

/-- A measurable empirical minimizer over a nonempty finite list, with
deterministic first-index tie breaking. -/
theorem cg_measurable_finset_argmin {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    (H : Finset I) (hH : H.Nonempty) (T : I → Ω → ℝ)
    (hT : ∀ i ∈ H, Measurable (T i)) :
    ∃ choice : Ω → H, Measurable (α := Ω) (β := H) choice ∧
      (∀ i : H, MeasurableSet (choice ⁻¹' ({i} : Set H))) ∧
      ∀ ω, ∀ i ∈ H, T (choice ω).val ω ≤ T i ω := by
  classical
  let e : Fin H.card ≃ H := H.equivFin.symm
  let Q (ω : Ω) (i : Fin H.card) : Prop := ∀ j : Fin H.card,
    T (e i).val ω ≤ T (e j).val ω
  let P (ω : Ω) (n : ℕ) : Prop := ∃ i : Fin H.card, i.val = n ∧ Q ω i
  have hQ (i : Fin H.card) : MeasurableSet {ω | Q ω i} := by
    have Hset : {ω | Q ω i} = ⋂ j : Fin H.card, {ω | T (e i).val ω ≤ T (e j).val ω} := by
      ext ω; simp [Q]
    rw [Hset]
    exact MeasurableSet.iInter (fun j => measurableSet_le
      (hT _ (e i).property) (hT _ (e j).property))
  have hP (n : ℕ) : MeasurableSet {ω | P ω n} := by
    rw [show {ω | P ω n} = ⋃ i : Fin H.card, {ω | i.val = n} ∩ {ω | Q ω i} by
      ext ω; simp [P]]
    exact MeasurableSet.iUnion (fun i => (MeasurableSet.const _).inter (hQ i))
  have hExists (ω : Ω) : ∃ n, P ω n := by
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image H (fun x => T x ω) hH
    let j := e.symm ⟨i,hi⟩
    refine ⟨j.val,j,rfl,?_⟩
    intro k
    simpa [j] using hmin (e k).val (e k).property
  obtain ⟨c, hc, hgood⟩ := CondGeoVerif.cg_measurable_first P hP hExists
  have hclt (ω : Ω) : c ω < H.card := by
    obtain ⟨i, hi, _⟩ := hgood ω
    exact hi ▸ i.isLt
  let ch (ω : Ω) : H := e ⟨c ω,hclt ω⟩
  have hsing (i : H) : MeasurableSet (ch ⁻¹' ({i} : Set H)) := by
    have heq : ch ⁻¹' ({i} : Set H) = c ⁻¹' ({(e.symm i).val} : Set ℕ) := by
      ext ω
      change ch ω = i ↔ c ω = (e.symm i).val
      constructor
      · intro hh
        simpa [ch] using congrArg (fun x => (e.symm x).val) hh
      · intro hh
        have he : (⟨c ω,hclt ω⟩ : Fin H.card) = e.symm i := Fin.ext hh
        simp [ch, he]
    rw [heq]
    exact hc (measurableSet_singleton _)
  refine ⟨ch, measurable_to_countable' hsing, hsing, ?_⟩
  · intro ω i hi
    obtain ⟨j, hj, hjmin⟩ := hgood ω
    have hr : j = (⟨c ω,hclt ω⟩ : Fin H.card) := Fin.ext hj
    have hh := hjmin (e.symm ⟨i,hi⟩)
    simpa [ch, hr] using hh

end CGSource46

-- CGChosenDirectionExact
section CGSource47

open MeasureTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace
namespace CondGeoVerif

theorem cg_protocol_max_column_measurable_exact {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    (hr : 0 < r) (W : Ω → Matrix (Fin d) (Fin r) ℝ)
    (hW : ∀ j, Measurable (fun ω => cgMatrixColumn (W ω) j)) :
    ∃ (j : Ω → Fin r) (v : Ω → Vec d), Measurable j ∧ Measurable v ∧
      (∀ ω, v ω = ‖cgMatrixColumn (W ω) (j ω)‖⁻¹ • cgMatrixColumn (W ω) (j ω)) ∧
      ∀ ω, 0 < frob (W ω) →
        ‖v ω‖ = 1 ∧ frob (W ω) ≤ Real.sqrt r*⟪v ω,cgMatrixColumn (W ω) (j ω)⟫ := by
  letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let U := (Finset.univ : Finset (Fin r))
  let T (j : Fin r) (ω : Ω) : ℝ := -‖cgMatrixColumn (W ω) j‖
  obtain ⟨c,hc,_,hm⟩ := cg_measurable_finset_argmin U Finset.univ_nonempty T
    (fun j _ => (hW j).norm.neg)
  let j (ω : Ω) : Fin r := (c ω).val
  have hj : Measurable j := measurable_subtype_coe.comp hc
  let z (ω : Ω) := cgMatrixColumn (W ω) (j ω)
  have hz : Measurable z := by
    have H : Measurable (fun p : Fin r × Ω => cgMatrixColumn (W p.2) p.1) :=
      measurable_from_prod_countable_right hW
    exact H.comp (hj.prodMk measurable_id)
  let v (ω : Ω) := ‖z ω‖⁻¹ • z ω
  refine ⟨j,v,hj,hz.norm.inv.smul hz,fun ω => rfl,fun ω hpos => ?_⟩
  have hmax (i : Fin r) : ‖cgMatrixColumn (W ω) i‖ ≤ ‖z ω‖ := by
    simpa [T,z,j] using hm ω i (Finset.mem_univ _)
  have hf : frob (W ω) ≤ Real.sqrt r*‖z ω‖ := by
    apply (sq_le_sq₀ (by unfold frob; positivity) (by positivity)).mp
    rw [cg_protocol_matrix_column_squares,mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _ : Fin r, ‖z ω‖^2 :=
        Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hmax i) 2)
      _ = _ := by simp
  have hp : 0 < ‖z ω‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) ?_
    intro h
    rw [← h,mul_zero] at hf
    exact hpos.not_ge hf
  have hv : ‖v ω‖=1 := by
    simp [v,norm_smul,abs_of_nonneg (inv_nonneg.mpr hp.le),hp.ne']
  have hi : ⟪v ω,z ω⟫=‖z ω‖ := by
    simp only [v,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [hp.ne']
    <;> ring
  exact ⟨hv,hi.symm ▸ hf⟩

end CondGeoVerif
end CGSource47

-- CGFrameAppend
section CGSource48

open MeasureTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace
namespace CondGeoVerif

noncomputable def cgAppendCol {d m : ℕ} (P : Matrix (Fin d) (Fin m) ℝ) (v : Vec d) :
    Matrix (Fin d) (Fin (m+1)) ℝ :=
  fun i j => Fin.lastCases (v i) (fun k => P i k) j

@[simp] theorem cg_protocol_append_col_old {d m : ℕ} (P : Matrix (Fin d) (Fin m) ℝ) (v : Vec d)
    (i : Fin d) (j : Fin m) : cgAppendCol P v i j.castSucc = P i j := by simp [cgAppendCol]

@[simp] theorem cg_protocol_append_col_last {d m : ℕ} (P : Matrix (Fin d) (Fin m) ℝ) (v : Vec d)
    (i : Fin d) : cgAppendCol P v i (Fin.last m) = v i := by simp [cgAppendCol]

theorem cg_protocol_matrix_append_measurable {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (P : Ω → Matrix (Fin d) (Fin m) ℝ) (v : Ω → Vec d)
    (hP : ∀ i j,Measurable (fun ω => P ω i j)) (hv : Measurable v) :
    ∀ i j,Measurable (fun ω => cgAppendCol (P ω) (v ω) i j) := by
  intro i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simpa only [cg_protocol_append_col_last,Function.comp_def] using
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.comp hv
  · simpa only [cg_protocol_append_col_old] using hP i k

theorem cg_protocol_matrix_append_old_coord {d m : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (v : Vec d) (x : Vec d) (j : Fin m) :
    revealed (cgAppendCol P v) x j.castSucc = revealed P x j := by
  change (∑ i,cgAppendCol P v i j.castSucc*x i) = ∑ i,P i j*x i
  simp

theorem cg_protocol_matrix_append_last_coord {d m : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (v : Vec d) (x : Vec d) :
    revealed (cgAppendCol P v) x (Fin.last m) = ⟪v,x⟫ := by
  change (∑ i,cgAppendCol P v i (Fin.last m)*x i) = _
  simp [PiLp.inner_apply,Real.inner_apply,mul_comm]

theorem cg_protocol_matrix_append_stiefel {d m : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (hP : P ∈ stiefel d m) (v : Vec d) (hv : ‖v‖=1) (horth : matVec Pᵀ v=0) :
    cgAppendCol P v ∈ stiefel d (m+1) := by
  have E : Pᵀ*P=1 := hP
  have H (i : Fin m) : ∑ j,P j i*v j = 0 := by
    exact congrArg (fun z : Vec m => z i) horth
  have J : ∑ j,(v j)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq,hv,one_pow]
  have hlast (j : Fin m) : Fin.last m ≠ j.castSucc := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_last,Fin.val_castSucc] at he
    omega
  change (cgAppendCol P v)ᵀ*cgAppendCol P v = 1
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [Matrix.mul_apply,Matrix.one_apply,pow_two] at J ⊢
      exact J
    · simp only [Matrix.mul_apply,Matrix.transpose_apply,cg_protocol_append_col_old,
        cg_protocol_append_col_last]
      rw [Matrix.one_apply_ne (hlast j)]
      simpa only [mul_comm] using H j
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Matrix.mul_apply,Matrix.transpose_apply,cg_protocol_append_col_old,
        cg_protocol_append_col_last]
      rw [Matrix.one_apply_ne (Ne.symm (hlast i))]
      exact H i
    · simp only [Matrix.mul_apply,Matrix.transpose_apply,cg_protocol_append_col_old]
      have E' := congr_fun (congr_fun E i) j
      simpa [Matrix.mul_apply,Matrix.one_apply] using E'

end CondGeoVerif
end CGSource48

-- CGCenteredCosh
section CGSource49

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace CondGeoVerif

theorem cg_protocol_centered_cosh_subgaussian {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (Z : X → ℝ)
    (hZ : Integrable Z P) (c : ℝ≥0)
    (hExp : ∀ t : ℝ, Integrable (fun x => Real.exp (t*Z x)) P)
    (hEven : ∀ t : ℝ, mgf Z P t + mgf Z P (-t) ≤ 2*Real.exp ((c:ℝ)*t^2/2)) :
    HasSubgaussianMGF (fun x => Z x - ∫ y,Z y ∂P) (2*c) P := by
  let m := ∫ y,Z y ∂P
  have E (t : ℝ) (x : X) : Real.exp (t*(Z x-m)) = Real.exp (t*Z x)*Real.exp (-t*m) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · intro t
    change Integrable (fun x => Real.exp (t*(Z x-m))) P
    simp_rw [E]
    exact (hExp t).mul_const _
  · intro t
    let a := mgf Z P t
    let b := mgf Z P (-t)
    let e := Real.exp ((c:ℝ)*t^2/2)
    have ha : 0 ≤ a := integral_nonneg (fun _ => (Real.exp_pos _).le)
    have hb : 0 ≤ b := integral_nonneg (fun _ => (Real.exp_pos _).le)
    have hex : Real.exp (-t*m) ≤ b := by
      have H := convexOn_exp.map_integral_le (μ := P) Real.continuous_exp.continuousOn
        isClosed_univ (Filter.Eventually.of_forall (fun x => mem_univ ((-t)*Z x)))
        (hZ.const_mul (-t)) (hExp (-t))
      change Real.exp (∫ x,(-t)*Z x ∂P) ≤ b at H
      rwa [integral_const_mul] at H
    have Hsum : (a+b)/2 ≤ e := by have H := hEven t; change a+b≤ 2*e at H; linarith
    have H2 := pow_le_pow_left₀ (show 0 ≤ (a+b)/2 by positivity) Hsum 2
    have Hab : a*b ≤ ((a+b)/2)^2 := by nlinarith only [sq_nonneg (a-b)]
    have HM : mgf (fun x => Z x-m) P t = a*Real.exp (-t*m) := by
      unfold mgf
      simp_rw [E,integral_mul_const]
      rfl
    rw [HM]
    calc
      _ ≤ a*b := mul_le_mul_of_nonneg_left hex ha
      _ ≤ ((a+b)/2)^2 := Hab
      _ ≤ e^2 := H2
      _ = Real.exp (((2*c : ℝ≥0):ℝ)*t^2/2) := by
        unfold e
        rw [pow_two,← Real.exp_add]
        simp only [NNReal.coe_mul,NNReal.coe_ofNat]
        congr 1 <;> ring

end CondGeoVerif

end CGSource49

-- CGChaosGenerating
section CGSource50

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace CondGeoVerif

theorem cg_gauss_inner_law {k : ℕ} (a : Vec k) :
    (gauss k).map (fun x => ⟪a,x⟫) = gaussianReal 0 (‖a‖^2).toNNReal := by
  let L : StrongDual ℝ (Vec k) := innerSL ℝ a
  change (stdGaussian (Vec k)).map L = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  dsimp [L]
  rw [innerSL_apply_norm]

theorem cg_gauss_inner_exp {k : ℕ} (a : Vec k) :
    (∫ x, Real.exp ⟪a,x⟫ ∂(gauss k)) = Real.exp (‖a‖^2/2) := by
  have H := mgf_gaussianReal (cg_gauss_inner_law a) 1
  simpa [mgf, Real.coe_toNNReal _ (sq_nonneg _), mul_comm, div_eq_mul_inv] using H

theorem cg_gauss_corr_mgf {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (a b : Vec k) :
    (∫ p, Real.exp (⟪a,p.1⟫ + ⟪b,p.2⟫) ∂(corrPair R)) =
      Real.exp ((‖a‖^2+‖b‖^2)/2 + ⟪a,matVec R b⟫) := by
  let B := sqrtGram R
  let T (p : Vec k × Vec k) := (p.1, matVec Rᵀ p.1 + matVec B p.2)
  have hT : Measurable T := measurable_fst.prodMk
    (((cg_matVec_continuous Rᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous B).measurable.comp measurable_snd))
  have hF : Measurable (fun p : Vec k × Vec k => Real.exp (⟪a,p.1⟫ + ⟪b,p.2⟫)) := by fun_prop
  change (∫ p, Real.exp (⟪a,p.1⟫ + ⟪b,p.2⟫) ∂(((gauss k).prod (gauss k)).map T)) = _
  rw [integral_map hT.aemeasurable hF.aestronglyMeasurable]
  have hpoint (p : Vec k × Vec k) :
      Real.exp (⟪a,(T p).1⟫ + ⟪b,(T p).2⟫) =
        Real.exp ⟪a + matVec R b,p.1⟫ * Real.exp ⟪matVec B b,p.2⟫ := by
    change Real.exp (⟪a,p.1⟫ + ⟪b,matVec Rᵀ p.1 + matVec B p.2⟫) = _
    have h1 : ⟪b,matVec Rᵀ p.1⟫ = ⟪matVec R b,p.1⟫ :=
      (cg_matVec_adjoint R b p.1).symm
    have h2 : ⟪b,matVec B p.2⟫ = ⟪matVec B b,p.2⟫ := by
      have hs : Bᵀ = B := cg_sqrtGram_symm R
      rw [cg_matVec_adjoint,hs]
    rw [← Real.exp_add, inner_add_left, inner_add_right, h1,h2]
    congr 1
    ring
  simp_rw [hpoint]
  have hprod :
      (∫ p : Vec k × Vec k, Real.exp ⟪a + matVec R b,p.1⟫ *
        Real.exp ⟪matVec B b,p.2⟫ ∂((gauss k).prod (gauss k))) =
        (∫ x, Real.exp ⟪a+matVec R b,x⟫ ∂(gauss k)) *
         (∫ x, Real.exp ⟪matVec B b,x⟫ ∂(gauss k)) :=
    integral_prod_mul (fun x : Vec k => Real.exp ⟪a+matVec R b,x⟫)
      (fun x : Vec k => Real.exp ⟪matVec B b,x⟫)
  rw [hprod,cg_gauss_inner_exp,cg_gauss_inner_exp,← Real.exp_add]
  congr 1
  have hbs : B * B = 1 - Rᵀ*R :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hR)
  have hRnorm : ‖matVec R b‖^2 = ⟪b,matVec (Rᵀ*R) b⟫ := by
    rw [← real_inner_self_eq_norm_sq,cg_matVec_adjoint,cg_matVec_mul]
  have hBnorm : ‖matVec B b‖^2 = ⟪b,matVec (1-Rᵀ*R) b⟫ := by
    rw [← real_inner_self_eq_norm_sq,cg_matVec_adjoint]
    change ⟪b,matVec Bᵀ (matVec B b)⟫ = _
    have ht : Bᵀ = B := cg_sqrtGram_symm R
    rw [ht,cg_matVec_mul,hbs]
  have hnorm : ‖matVec R b‖^2 + ‖matVec B b‖^2 = ‖b‖^2 := by
    rw [hRnorm,hBnorm,← inner_add_right,← real_inner_self_eq_norm_sq]
    congr 1
    have H : matVec (1 : Matrix (Fin k) (Fin k) ℝ) b = b := by simp [matVec]
    conv_rhs => rw [← H]
    ext i
    change (∑ j, (Rᵀ*R) i j * b j) + (∑ j, (1-Rᵀ*R) i j * b j) =
      ∑ j, (1 : Matrix (Fin k) (Fin k) ℝ) i j * b j
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← add_mul, Matrix.sub_apply]
    ring
  rw [norm_add_sq_real]
  linarith

/-- Normalized exponential vector for the Gaussian Hermite generating function. -/
noncomputable def cgExpVector {k : ℕ} (a x : Vec k) :=
  Real.exp (⟪a,x⟫ - ‖a‖^2/2)

theorem cg_gauss_expVector_mean {k : ℕ} (a : Vec k) :
    (∫ x, cgExpVector a x ∂(gauss k)) = 1 := by
  unfold cgExpVector
  simp_rw [Real.exp_sub]
  rw [integral_div,cg_gauss_inner_exp,div_self (Real.exp_ne_zero _)]

theorem cg_corr_expVector_inner {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (a b : Vec k) :
    (∫ p, cgExpVector a p.1 * cgExpVector b p.2 ∂(corrPair R)) =
       Real.exp ⟪a,matVec R b⟫ := by
  have H (p : Vec k × Vec k) : cgExpVector a p.1 * cgExpVector b p.2 =
      Real.exp (⟪a,p.1⟫ + ⟪b,p.2⟫) / Real.exp ((‖a‖^2+‖b‖^2)/2) := by
    unfold cgExpVector
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  simp_rw [H]
  rw [integral_div,cg_gauss_corr_mgf R hR,Real.exp_add]
  field_simp [Real.exp_ne_zero]

theorem cg_expVector_gauss_inner {k : ℕ} (a b : Vec k) :
    (∫ x, cgExpVector a x * cgExpVector b x ∂(gauss k)) = Real.exp ⟪a,b⟫ := by
  have H (x : Vec k) : cgExpVector a x * cgExpVector b x =
      Real.exp ⟪a+b,x⟫ / Real.exp ((‖a‖^2+‖b‖^2)/2) := by
    unfold cgExpVector
    rw [← Real.exp_add, ← Real.exp_sub, inner_add_left]
    congr 1
    ring
  simp_rw [H]
  rw [integral_div,cg_gauss_inner_exp, norm_add_sq_real]
  have hh : (‖a‖^2 + 2 * ⟪a,b⟫ + ‖b‖^2)/2 = (‖a‖^2+‖b‖^2)/2 + ⟪a,b⟫ := by ring
  rw [hh, Real.exp_add]
  field_simp [Real.exp_ne_zero]

end CondGeoVerif

end CGSource50

-- CGGaussianWeightedCosh
section CGSource51

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_inner_mgf_integral {d : ℕ} (a : Vec d) (t : ℝ) :
    (∫ x, Real.exp (t*⟪a,x⟫) ∂gauss d) = Real.exp (‖a‖^2*t^2/2) := by
  have H := mgf_gaussianReal (cg_gauss_inner_law a) t
  change _ = _ at H
  simpa [Real.coe_toNNReal _ (sq_nonneg ‖a‖),mgf] using H

theorem cg_protocol_bounded_weight_exp {m d : ℕ} (a : Vec m → Vec d) (ha : Measurable a)
    (B : ℝ≥0) (hB : ∀ u,‖a u‖ ≤ B) (t : ℝ) :
    let F (p : Vec m × Vec d) := Real.exp (t*⟪a p.1,p.2⟫)
    Integrable F ((gauss m).prod (gauss d)) ∧
    (∫ p,F p ∂((gauss m).prod (gauss d))) ≤ Real.exp ((B:ℝ)^2*t^2/2) := by
  intro F
  have J : Measurable (fun p : Vec m × Vec d => ⟪a p.1,p.2⟫) :=
    (continuous_inner : Continuous fun p : Vec d × Vec d => ⟪p.1,p.2⟫).measurable.comp
      ((ha.comp measurable_fst).prodMk measurable_snd)
  have hF : Measurable F := Real.continuous_exp.measurable.comp (J.const_mul t)
  have H (u : Vec m) : (∫ z,F (u,z) ∂gauss d) = Real.exp (‖a u‖^2*t^2/2) :=
    cg_protocol_inner_mgf_integral (a u) t
  have h2 (u : Vec m) : ‖a u‖^2 ≤ (B:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (hB u) 2
  have hb (u : Vec m) : (∫ z,F (u,z) ∂gauss d) ≤ Real.exp ((B:ℝ)^2*t^2/2) := by
    rw [H u]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (h2 u) (sq_nonneg t)])
  have hs (u : Vec m) : Integrable (fun z => F (u,z)) (gauss d) := by
    have Hmgf : 0 < mgf (fun z : Vec d => ⟪a u,z⟫) (gauss d) t := by
      change 0 < ∫ z,F (u,z) ∂gauss d
      rw [H u]
      exact Real.exp_pos _
    exact mgf_pos_iff.mp Hmgf
  have hIf : Integrable F ((gauss m).prod (gauss d)) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall hs,?_⟩
    have hm := hF.stronglyMeasurable.norm.integral_prod_right'
      (ν:=gauss d)
    apply Integrable.of_bound hm.aestronglyMeasurable (Real.exp ((B:ℝ)^2*t^2/2))
    filter_upwards [] with u
    have Hpos : 0 ≤ ∫ z,F (u,z) ∂gauss d := (H u).symm ▸ (Real.exp_pos _).le
    have he (z : Vec d) : ‖F (u,z)‖ = F (u,z) :=
      Real.norm_of_nonneg (Real.exp_pos _).le
    simp_rw [he, Real.norm_of_nonneg Hpos]
    exact hb u
  refine ⟨hIf,?_⟩
  rw [integral_prod F hIf]
  simpa using integral_mono hIf.integral_prod_left
    (integrable_const (Real.exp ((B:ℝ)^2*t^2/2)) (μ:=gauss m)) hb

set_option maxHeartbeats 850000 in
theorem cg_protocol_weighted_gauss_cosh_centered {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → (Vec m × Vec d)) (hT : Measurable T)
    (hLaw : P.map T = (gauss m).prod (gauss d))
    (a : Vec m → Vec d) (ha : Measurable a) (B : ℝ≥0) (hB : ∀ u,‖a u‖ ≤ B)
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZi : Integrable Z P)
    (hdom : ∀ x, |Z x| ≤ |⟪a (T x).1,(T x).2⟫|) :
    HasSubgaussianMGF (fun x => Z x - ∫ y,Z y ∂P) (2*B^2) P := by
  let L (x : Ω) := ⟪a (T x).1,(T x).2⟫
  have GA (t : ℝ) :
      Integrable (fun x => Real.exp (t*L x)) P ∧
      (∫ x,Real.exp (t*L x) ∂P) ≤ Real.exp ((B:ℝ)^2*t^2/2) := by
    obtain ⟨hF,hB⟩ := cg_protocol_bounded_weight_exp a ha B hB t
    let F (p : Vec m × Vec d) := Real.exp (t*⟪a p.1,p.2⟫)
    have hFmap : Integrable F (P.map T) := hLaw.symm ▸ hF
    refine ⟨hFmap.comp_measurable hT,?_⟩
    change (∫ x,F (T x) ∂P) ≤ _
    rw [← integral_map hT.aemeasurable hFmap.aestronglyMeasurable,hLaw]
    exact hB
  have Hpoint (t : ℝ) (x : Ω) :
      Real.exp (t*Z x)+Real.exp ((-t)*Z x) ≤ Real.exp (t*L x)+Real.exp ((-t)*L x) := by
    have H : |t*Z x| ≤ |t*L x| := by
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left (hdom x) (abs_nonneg t)
    have H' := Real.cosh_le_cosh.mpr H
    simp only [Real.cosh_eq] at H'
    simpa [neg_mul] using (show _ ≤ _ by
      linarith only [H'] : Real.exp (t*Z x)+Real.exp (-(t*Z x)) ≤
        Real.exp (t*L x)+Real.exp (-(t*L x)))
  have expZ (t : ℝ) : Integrable (fun x => Real.exp (t*Z x)) P := by
    refine ((GA t).1.add (GA (-t)).1).mono'
      (Real.continuous_exp.measurable.comp (hZ.const_mul t)).aestronglyMeasurable ?_
    filter_upwards [] with x
    change ‖Real.exp (t*Z x)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (le_add_of_nonneg_right (Real.exp_pos _).le).trans (Hpoint t x)
  apply cg_protocol_centered_cosh_subgaussian P Z hZi (B^2) expZ
  intro t
  unfold mgf
  rw [← integral_add (expZ t) (expZ (-t))]
  have H := integral_mono ((expZ t).add (expZ (-t))) ((GA t).1.add (GA (-t)).1) (Hpoint t)
  change (∫ x,Real.exp (t*Z x)+Real.exp ((-t)*Z x) ∂P) ≤
    ∫ x,Real.exp (t*L x)+Real.exp ((-t)*L x) ∂P at H
  have K := integral_add (GA t).1 (GA (-t)).1
  change (∫ x,Real.exp (t*L x)+Real.exp ((-t)*L x) ∂P) =
    (∫ x,Real.exp (t*L x) ∂P)+∫ x,Real.exp ((-t)*L x) ∂P at K
  rw [K] at H
  have HX := (GA t).2
  have HY := (GA (-t)).2
  rw [neg_sq] at HY
  simp only [NNReal.coe_pow]
  linarith only [H,HX,HY]

end CondGeoVerif

end CGSource51

-- CGCenteredDominated
section CGSource52

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_dominated_gauss_centered {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L Z : Ω → ℝ)
    (B : ℝ≥0) (hZ : Measurable Z) (hZi : Integrable Z P)
    (hdom : ∀ x, |Z x| ≤ |L x|)
    (GA : ∀ t : ℝ, Integrable (fun x => Real.exp (t*L x)) P ∧
      (∫ x,Real.exp (t*L x) ∂P) ≤ Real.exp ((B:ℝ)^2*t^2/2)) :
    HasSubgaussianMGF (fun x => Z x - ∫ y,Z y ∂P) (2*B^2) P := by
  have Hpoint (t : ℝ) (x : Ω) :
      Real.exp (t*Z x)+Real.exp ((-t)*Z x) ≤ Real.exp (t*L x)+Real.exp ((-t)*L x) := by
    have H : |t*Z x| ≤ |t*L x| := by
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left (hdom x) (abs_nonneg t)
    have H' := Real.cosh_le_cosh.mpr H
    simp only [Real.cosh_eq] at H'
    simpa [neg_mul] using (show _ ≤ _ by
      linarith only [H'] : Real.exp (t*Z x)+Real.exp (-(t*Z x)) ≤
        Real.exp (t*L x)+Real.exp (-(t*L x)))
  have expZ (t : ℝ) : Integrable (fun x => Real.exp (t*Z x)) P := by
    refine ((GA t).1.add (GA (-t)).1).mono'
      (Real.continuous_exp.measurable.comp (hZ.const_mul t)).aestronglyMeasurable ?_
    filter_upwards [] with x
    change ‖Real.exp (t*Z x)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (le_add_of_nonneg_right (Real.exp_pos _).le).trans (Hpoint t x)
  apply cg_protocol_centered_cosh_subgaussian P Z hZi (B^2) expZ
  intro t
  unfold mgf
  rw [← integral_add (expZ t) (expZ (-t))]
  have H := integral_mono ((expZ t).add (expZ (-t))) ((GA t).1.add (GA (-t)).1) (Hpoint t)
  change (∫ x,Real.exp (t*Z x)+Real.exp ((-t)*Z x) ∂P) ≤
    ∫ x,Real.exp (t*L x)+Real.exp ((-t)*L x) ∂P at H
  have K := integral_add (GA t).1 (GA (-t)).1
  change (∫ x,Real.exp (t*L x)+Real.exp ((-t)*L x) ∂P) =
    (∫ x,Real.exp (t*L x) ∂P)+∫ x,Real.exp ((-t)*L x) ∂P at K
  rw [K] at H
  have HX := (GA t).2
  have HY := (GA (-t)).2
  rw [neg_sq] at HY
  simp only [NNReal.coe_pow]
  linarith only [H,HX,HY]

end CondGeoVerif

end CGSource52

-- CGLiftRisk
section CGSource53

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

end CondGeoVerif
end CGSource53

-- CGLiftMatrix
section CGSource54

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

end CondGeoVerif
end CGSource54

-- CGMatrixDirection
section CGSource55

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace CondGeoVerif

noncomputable def cgMatrixScore {d r : ℕ} (M A : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  ∑ i,∑ j,M i j * A i j

set_option maxHeartbeats 1300000 in
theorem cg_protocol_matrix_direction {d m k r : ℕ} (μ : Measure (Vec d × Bool))
    [IsProbabilityMeasure μ] (hμ : GaussMarginal μ)
    (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m)
    (M : Matrix (Fin d) (Fin r) ℝ) (hM : frob M ≤ 1)
    (f : Vec k → Bool) (hf : Measurable f)
    (γ : Vec m → Vec r) (hγ : Measurable γ) (B : ℝ≥0) (hB : ∀ u,‖γ u‖ ≤ B) :
    HasSubgaussianMGF (fun p => cgMatrixScore M (matObs f P γ p) -
      cgMatrixScore M (vecStat μ f P γ)) (2*B^2) μ := by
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
    apply (H.norm.const_mul (B:ℝ)).mono' hm
    filter_upwards [] with p
    change ‖resid P p.1 i * γ (revealed P p.1) j * E p‖ ≤ (B:ℝ) * ‖resid P p.1 i‖
    rw [norm_mul,norm_mul,Real.norm_eq_abs (E p),abs_of_nonneg (heb p).1]
    have hG' := (PiLp.norm_apply_le (γ (revealed P p.1)) j).trans (hB _)
    calc
      _ ≤ ‖resid P p.1 i‖ * ‖γ (revealed P p.1) j‖ :=
        mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (heb p).2
      _ ≤ ‖resid P p.1 i‖ * (B:ℝ) := mul_le_mul_of_nonneg_left hG' (norm_nonneg _)
      _ = _ := mul_comm _ _
  let Z (p : Vec d × Bool) := cgMatrixScore M (matObs f P γ p)
  let a (u : Vec m) := matVec M (γ u)
  let Q : Matrix (Fin d) (Fin d) ℝ := 1-P*Pᵀ
  let L (p : Vec d × Bool) := ⟪a (revealed P p.1),resid P p.1⟫
  have hc (i : Fin d) : Continuous (fun x : Vec d => resid P x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
      (continuous_id.sub ((cg_matVec_continuous P).comp (cg_matVec_continuous Pᵀ)))
  have hz : Measurable Z :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (((hc i).measurable.comp measurable_fst).mul (hG j) |>.mul hE).const_mul (M i j)
  have hzi : Integrable Z μ :=
    integrable_finset_sum _ (fun i _ =>
      integrable_finset_sum _ (fun j _ => (hi i j).const_mul (M i j)))
  have hm : (∫ p, Z p ∂μ) = cgMatrixScore M (vecStat μ f P γ) := by
    unfold Z cgMatrixScore
    rw [integral_finset_sum _ (fun i _ =>
      integrable_finset_sum _ (fun j _ => (hi i j).const_mul (M i j)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => (hi i j).const_mul (M i j))]
    simp_rw [integral_const_mul]
    rfl
  have dom (p : Vec d × Bool) : |Z p| ≤ |L p| := by
    have eq : E p * L p = Z p := by
      unfold L a Z cgMatrixScore
      simp only [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change E p * ((∑ j,M i j * γ (revealed P p.1) j) * resid P p.1 i) = _
      simp only [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change _ = M i j * (resid P p.1 i * γ (revealed P p.1) j * E p)
      ring
    rw [← eq, abs_mul, abs_of_nonneg (heb p).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (heb p).2
  have ha : Measurable a := (cg_matVec_continuous M).measurable.comp hγ
  let F (p : Vec d × Bool) := (revealed P p.1,resid P p.1)
  have hF0 : Measurable (fun x : Vec d => (revealed P x,resid P x)) :=
    (cg_matVec_continuous Pᵀ).measurable.prodMk
      (continuous_id.sub ((cg_matVec_continuous P).comp (cg_matVec_continuous Pᵀ))).measurable
  have hF : Measurable F := hF0.comp measurable_fst
  have hLaw : μ.map F = (gauss m).prod ((gauss d).map (matVec Q)) := by
    rw [show F = (fun x : Vec d => (revealed P x,resid P x)) ∘ Prod.fst from rfl,
      ← Measure.map_map hF0 measurable_fst, show μ.map Prod.fst = gauss d from hμ]
    exact cg_protocol_residual_gauss_joint P hP
  let T : Vec m × Vec d → Vec m × Vec d := Prod.map id (matVec Q)
  have hT : Measurable T := measurable_fst.prodMk
      ((cg_matVec_continuous Q).measurable.comp measurable_snd)
  have hLaw' : μ.map F = ((gauss m).prod (gauss d)).map T := by
    rw [hLaw,show ((gauss m).prod (gauss d)).map T =
      ((gauss m).map id).prod ((gauss d).map (matVec Q)) from
        (Measure.map_prod_map _ _ measurable_id (cg_matVec_continuous Q).measurable).symm, Measure.map_id]
  have hs : Qᵀ = Q := (cg_protocol_stiefel_residual_algebra P hP).1
  let a' (u : Vec m) := matVec Q (a u)
  have ha' : Measurable a' := (cg_matVec_continuous Q).measurable.comp ha
  have hb' (u : Vec m) : ‖a' u‖ ≤ B :=
    (cg_protocol_residual_test_direction_bound P hP M hM (γ u)).trans (hB u)
  have GA (t : ℝ) : Integrable (fun p => Real.exp (t*L p)) μ ∧
      (∫ p, Real.exp (t*L p) ∂μ) ≤ Real.exp ((B:ℝ)^2*t^2/2) := by
    let V (p : Vec m × Vec d) := Real.exp (t*⟪a p.1,p.2⟫)
    have hV : Measurable V := Real.continuous_exp.measurable.comp
      ((continuous_inner.measurable.comp ((ha.comp measurable_fst).prodMk measurable_snd)).const_mul t)
    have hVT : V ∘ T = (fun p : Vec m × Vec d => Real.exp (t*⟪a' p.1,p.2⟫)) := by
      funext p
      change Real.exp (t*⟪a p.1,matVec Q p.2⟫) = Real.exp (t*⟪matVec Q (a p.1),p.2⟫)
      rw [cg_matVec_adjoint Q (a p.1) p.2,hs]
    obtain ⟨hb1,hb2⟩ := cg_protocol_bounded_weight_exp a' ha' B hb' t
    have hVi : Integrable V (μ.map F) := by
      rw [hLaw',integrable_map_measure hV.aestronglyMeasurable hT.aemeasurable,hVT]
      exact hb1
    refine ⟨hVi.comp_measurable hF,?_⟩
    change (∫ p,V (F p) ∂μ) ≤ _
    rw [← integral_map hF.aemeasurable hVi.aestronglyMeasurable,hLaw',
      integral_map hT.aemeasurable hV.aestronglyMeasurable]
    change (∫ p, (V ∘ T) p ∂((gauss m).prod (gauss d))) ≤ _
    rw [hVT]
    exact hb2
  rw [← hm]
  exact cg_protocol_dominated_gauss_centered μ L Z B hz hzi dom GA

end CondGeoVerif

end CGSource55

-- CGExactMatrixTail
section CGSource56

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace CondGeoVerif

noncomputable def cgFlatten {d r : ℕ} (W : Matrix (Fin d) (Fin r) ℝ) : Vec (d*r) :=
  WithLp.toLp 2 (fun i => W (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

noncomputable def cgUnflatten {d r : ℕ} (z : Vec (d*r)) : Matrix (Fin d) (Fin r) ℝ :=
  fun i j => z (finProdFinEquiv (i,j))

theorem cg_protocol_matrix_flat_norm {d r : ℕ} (W : Matrix (Fin d) (Fin r) ℝ) :
    ‖cgFlatten W‖ = frob W := by
  rw [EuclideanSpace.norm_eq, frob]
  congr 1
  calc
    _ = ∑ p : Fin d × Fin r,W p.1 p.2 ^ 2 := by
      apply Fintype.sum_equiv (finProdFinEquiv : Fin d × Fin r ≃ Fin (d*r)).symm
      intro i
      simp only [cgFlatten,Real.norm_eq_abs,sq_abs]
    _ = _ := Fintype.sum_prod_type _

theorem cg_protocol_matrix_flat_inverse {d r : ℕ} (z : Vec (d*r)) :
    cgFlatten (cgUnflatten (d:=d) (r:=r) z) = z := by
  ext i
  change z (finProdFinEquiv ((finProdFinEquiv : Fin d × Fin r ≃ Fin (d*r)).symm i)) = z i
  rw [Equiv.apply_symm_apply]

theorem cg_protocol_matrix_flat_inner {d r : ℕ} (z : Vec (d*r))
    (W : Matrix (Fin d) (Fin r) ℝ) :
    ⟪z,cgFlatten W⟫ = cgMatrixScore (cgUnflatten z) W := by
  simp only [PiLp.inner_apply,Real.inner_apply,cgMatrixScore]
  calc
    _ = ∑ p : Fin d × Fin r,cgUnflatten z p.1 p.2 * W p.1 p.2 := by
      apply Fintype.sum_equiv (finProdFinEquiv : Fin d × Fin r ≃ Fin (d*r)).symm
      intro i
      let p := (finProdFinEquiv : Fin d × Fin r ≃ Fin (d*r)).symm i
      change z i * W p.1 p.2 = z (finProdFinEquiv (p.1,p.2)) * W p.1 p.2
      have hp : finProdFinEquiv (p.1,p.2) = i := Equiv.apply_symm_apply _ _
      rw [hp]
    _ = _ := Fintype.sum_prod_type _

theorem cg_protocol_score_empirical {d r n : ℕ} (M A : Matrix (Fin d) (Fin r) ℝ)
    (W : Fin n → Matrix (Fin d) (Fin r) ℝ) (hn : 0 < n) :
    cgMatrixScore M ((1/(n:ℝ)) • (∑ i,W i) - A) =
      (1/(n:ℝ))*∑ i,(cgMatrixScore M (W i)-cgMatrixScore M A) := by
  have ha (a : ℝ) : cgMatrixScore M (a • (∑ i,W i) - A) =
      a * (∑ i,cgMatrixScore M (W i)) - cgMatrixScore M A := by
    unfold cgMatrixScore
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,mul_sub,
      Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    calc
      _ = ∑ i,∑ j,∑ k, a * (M i j * W k i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = ∑ i,∑ k,∑ j, a * (M i j * W k i j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ k,∑ i,∑ j, a * (M i j * W k i j) := Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  rw [ha,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hnr]
  <;> ring

set_option maxHeartbeats 1300000 in
theorem cg_protocol_matrix_tail {d m k r : ℕ} (hkm : k ≤ m) (hmd : m ≤ d) {B : ℝ} (hB : 0 < B)
    (f : Vec k → Bool) (hf : Measurable f) (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m)
    (γ : Vec m → Vec r) (hγ : Measurable γ) (hγB : ∀ u, ‖γ u‖ ≤ B)
    (μ : ProbabilityMeasure (Vec d × Bool)) (hμ : GaussMarginal (μ : Measure (Vec d × Bool)))
    (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    sampleLaw μ n
        {s | ξ < frob ((1 / (n : ℝ)) • (∑ i, matObs f P γ (s i)) -
          vecStat (μ : Measure (Vec d × Bool)) f P γ)}
      ≤ ENNReal.ofReal (2 * 5 ^ (d * r) * Real.exp (-((n : ℝ) * ξ ^ 2) / (64 * B ^ 2))) := by
  exact CondGeoVerif.eq_A_1 hkm hmd hB f hf P hP γ hγ hγB μ hμ n ξ hξ

end CondGeoVerif
end CGSource56

-- CGFreshMatrixFit
section CGSource57

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

theorem cg_protocol_param_matVec {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (P : Ω → Matrix (Fin m) (Fin n) ℝ) (x : Ω → Vec n)
    (hP : ∀ i j,Measurable (fun ω => P ω i j)) (hx : Measurable x) :
    Measurable (fun ω => matVec (P ω) (x ω)) := by
  apply (PiLp.continuous_toLp 2 (fun _:Fin m => ℝ)).measurable.comp
  apply measurable_pi_lambda
  intro i
  change Measurable (fun ω : Ω => ∑ j : Fin n, P ω i j*x ω j)
  exact Finset.measurable_sum Finset.univ fun j _ => (hP i j).mul
    ((PiLp.continuous_apply 2 (fun _:Fin n => ℝ) j).measurable.comp hx)

theorem cg_protocol_param_matObs {Ω : Type*} [MeasurableSpace Ω] {d m k r : ℕ}
    (P : Ω → Matrix (Fin d) (Fin m) ℝ) (p : Ω → Vec d × Bool)
    (hP : ∀ i j,Measurable (fun ω => P ω i j)) (hp : Measurable p)
    (f : Vec k → Bool) (hf : Measurable f)
    (γ : Vec m → Vec r) (hγ : Measurable γ) (i : Fin d) (j : Fin r) :
    Measurable (fun ω => matObs f (P ω) γ (p ω) i j) := by
  have hx : Measurable (fun ω => (p ω).1) := measurable_fst.comp hp
  have hy : Measurable (fun ω => (p ω).2) := measurable_snd.comp hp
  have hu : Measurable (fun ω => revealed (P ω) (p ω).1) :=
    cg_protocol_param_matVec (fun ω => (P ω)ᵀ) (fun ω => (p ω).1)
      (fun a b => hP b a) hx
  have hz : Measurable (fun ω => resid (P ω) (p ω).1) := hx.sub
    (cg_protocol_param_matVec P _ hP hu)
  have ht : Measurable (fun ω => f (anchorCoords k (revealed (P ω) (p ω).1))) :=
    hf.comp ((cg_matVec_continuous (coordFrame m k)ᵀ).measurable.comp hu)
  have he : Measurable (fun ω => errInd f (P ω) (p ω)) := by
    apply cg_ind_measurable.comp
    have H := (measurableSet_eq_fun hy ht).compl
    apply measurable_to_bool
    convert H using 1
    ext ω
    change decide ((p ω).2 ≠ f (anchorCoords k (revealed (P ω) (p ω).1))) = true ↔ _
    simp only [decide_eq_true_eq,Set.mem_compl_iff,Set.mem_setOf_eq]
  exact (((PiLp.continuous_apply 2 (fun _:Fin d => ℝ) i).measurable.comp hz).mul
    ((PiLp.continuous_apply 2 (fun _:Fin r => ℝ) j).measurable.comp (hγ.comp hu))).mul he

set_option maxHeartbeats 850000 in
theorem cg_protocol_matrix_fit_joint_bad {Ω : Type*} [MeasurableSpace Ω] {d m k r n : ℕ}
    (P : Ω → Matrix (Fin d) (Fin m) ℝ)
    (hP : ∀ i j,Measurable (fun ω => P ω i j))
    (f : Vec k → Bool) (hf : Measurable f) (γ : Vec m → Vec r) (hγ : Measurable γ)
    (μ : Measure (Vec d × Bool)) [IsProbabilityMeasure μ] (ξ : ℝ) :
    MeasurableSet {w : Ω × (Fin n → Vec d × Bool) |
      ξ < frob ((1/(n:ℝ)) • (∑ i,matObs f (P w.1) γ (w.2 i)) -
        vecStat μ f (P w.1) γ)} := by
  have hv (i : Fin d) (j : Fin r) : Measurable (fun θ => vecStat μ f (P θ) γ i j) := by
    have h := cg_protocol_param_matObs (fun w : Ω × (Vec d × Bool) => P w.1) Prod.snd
      (fun i j => (hP i j).comp measurable_fst) measurable_snd f hf γ hγ i j
    exact (h.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  have hA (i : Fin d) (j : Fin r) :
      Measurable (fun w : Ω × (Fin n → Vec d × Bool) =>
        (((1/(n:ℝ)) • (∑ k,matObs f (P w.1) γ (w.2 k))) - vecStat μ f (P w.1) γ) i j) := by
    have H (k : Fin n) : Measurable (fun w : Ω × (Fin n → Vec d × Bool) =>
        matObs f (P w.1) γ (w.2 k) i j) :=
      cg_protocol_param_matObs (fun w : Ω × (Fin n → Vec d × Bool) => P w.1) (fun w => w.2 k)
        (fun i j => (hP i j).comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_snd) f hf γ hγ i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
    exact ((Finset.measurable_sum _ fun k _ => H k).const_mul _).sub
      ((hv i j).comp measurable_fst)
  apply measurableSet_lt measurable_const
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => (hA i j).pow_const 2)

theorem cg_protocol_matrix_fit_fresh {Ω : Type*} [MeasurableSpace Ω] {d m k r : ℕ}
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hkm : k ≤ m) (hmd : m ≤ d) {B : ℝ} (hB : 0 < B)
    (P : Ω → Matrix (Fin d) (Fin m) ℝ)
    (hP : ∀ i j,Measurable (fun ω => P ω i j)) (hs : ∀ ω,P ω ∈ stiefel d m)
    (f : Vec k → Bool) (hf : Measurable f) (γ : Vec m → Vec r) (hγ : Measurable γ)
    (hγB : ∀ u,‖γ u‖ ≤ B) (μ : ProbabilityMeasure (Vec d × Bool))
    (hμ : GaussMarginal (μ : Measure (Vec d × Bool))) (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    (ν.prod (sampleLaw μ n)) {w : Ω × (Fin n → Vec d × Bool) |
      ξ < frob ((1/(n:ℝ)) • (∑ i,matObs f (P w.1) γ (w.2 i)) -
        vecStat (μ : Measure (Vec d × Bool)) f (P w.1) γ)} ≤
      ENNReal.ofReal (2 * 5 ^ (d * r) * Real.exp (-((n:ℝ)*ξ^2)/(64*B^2))) := by
  have hπ : IsProbabilityMeasure (sampleLaw μ n) := by unfold sampleLaw; infer_instance
  apply cg_protocol_sections_upper ν (sampleLaw μ n)
    (cg_protocol_matrix_fit_joint_bad P hP f hf γ hγ μ ξ)
  intro w
  exact cg_protocol_matrix_tail hkm hmd hB f hf (P w) (hs w) γ hγ hγB μ hμ n ξ hξ

end CondGeoVerif
end CGSource57

-- CGIIDCoordinateMoments
section CGSource58

open MeasureTheory ProbabilityTheory Set

namespace CondGeoVerif

theorem cg_protocol_iid_eval_integral {I X : Type*} [Fintype I] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (i : I) (f : X → ℝ) (hf : Measurable f) :
    (∫ w : I → X, f (w i) ∂Measure.pi (fun _ => P)) = ∫ x,f x ∂P := by
  let v (w : I → X) := w i
  have E := measurePreserving_eval (fun _ : I => P) i
  have he : (Measure.pi (fun _ : I => P)).map v = P := E.map_eq
  exact (integral_map E.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (congrArg (fun μ : Measure X => ∫ x,f x ∂μ) he)

theorem cg_protocol_iid_eval_indep {I X : Type*} [Fintype I] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] :
    iIndepFun (fun (i : I) (w : I → X) => w i) (Measure.pi (fun _ : I => P)) :=
  iIndepFun_pi (X := fun _ : I => (id : X → X)) (fun _ => aemeasurable_id)

theorem cg_protocol_iid_pair_map {I X : Type*} [Fintype I] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {i j : I} (h : i ≠ j) :
    (Measure.pi (fun _ : I => P)).map (fun w : I → X => (w i,w j)) = P.prod P := by
  have H := (cg_protocol_iid_eval_indep (I:=I) P).indepFun h
  have hi := measurePreserving_eval (fun _ : I => P) i
  have hj := measurePreserving_eval (fun _ : I => P) j
  exact (H.map_prod_eq_prod_map_map hi.measurable.aemeasurable hj.measurable.aemeasurable).trans
    (congrArg₂ Measure.prod hi.map_eq hj.map_eq)

theorem cg_protocol_iid_singleton_factor {I X : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (i : I) (T : Finset I) (hi : i ∉ T)
    (a : X → ℝ) (g : (T → X) → ℝ) (ha : Measurable a) (hg : Measurable g) :
    (∫ w : I → X, a (w i) * g (fun j : T => w j) ∂Measure.pi (fun _ : I => P)) =
    (∫ x,a x ∂P) * ∫ w : I → X,g (fun j : T => w j) ∂Measure.pi (fun _ : I => P) := by
  let S : Finset I := {i}
  have d : Disjoint S T := Finset.disjoint_singleton_left.mpr hi
  have h := (cg_protocol_iid_eval_indep (I:=I) P).indepFun_finset S T d
    (fun j => measurable_pi_apply j)
  let a' (z : S → X) := a (z ⟨i,Finset.mem_singleton_self i⟩)
  have ha' : Measurable a' := ha.comp (measurable_pi_apply _)
  have H := (h.comp ha' hg).integral_fun_mul_eq_mul_integral
    (ha.comp (measurable_pi_apply i)).aestronglyMeasurable
    (hg.comp (measurable_pi_lambda _ (fun j : T => measurable_pi_apply j.val))).aestronglyMeasurable
  change (∫ w : I → X, a (w i) * g (fun j : T => w j) ∂Measure.pi (fun _ : I => P)) = _ at H
  change (∫ w : I → X, a (w i) * g (fun j : T => w j) ∂Measure.pi (fun _ : I => P)) =
    (∫ w : I → X, a (w i) ∂Measure.pi (fun _ : I => P)) *
      ∫ w : I → X, g (fun j : T => w j) ∂Measure.pi (fun _ : I => P) at H
  rw [H,cg_protocol_iid_eval_integral P i a ha]

theorem cg_protocol_iid_quad_singleton_zero {I X : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (i j k l : I) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (a b c d : X → ℝ) (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (hmean : (∫ x,a x ∂P) = 0) :
    (∫ w : I → X, a (w i) * b (w j) * (c (w k) * d (w l)) ∂Measure.pi (fun _ : I => P)) = 0 := by
  let T : Finset I := {j,k,l}
  have hi : i ∉ T := by simp [T,hij,hik,hil]
  let jt : T := ⟨j,by simp [T]⟩
  let kt : T := ⟨k,by simp [T]⟩
  let lt : T := ⟨l,by simp [T]⟩
  let g (w : T → X) := b (w jt) * (c (w kt) * d (w lt))
  have hg : Measurable g := (hb.comp (measurable_pi_apply jt)).mul
    ((hc.comp (measurable_pi_apply kt)).mul (hd.comp (measurable_pi_apply lt)))
  have H := cg_protocol_iid_singleton_factor P i T hi a g ha hg
  rw [hmean,zero_mul] at H
  simp only [mul_assoc]
  exact H

end CondGeoVerif

end CGSource58

-- CGAdaptiveGaussianScores
section CGSource59

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace CondGeoVerif

def cgRevealPrefix {I : Type*} [Fintype I] [LinearOrder I] (i : I) : Finset I :=
  Finset.univ.filter (fun j => j < i)

theorem cg_protocol_prefix_mem {I : Type*} [Fintype I] [LinearOrder I]
    {i j : I} : j ∈ cgRevealPrefix i ↔ j < i := by
  simp [cgRevealPrefix]

noncomputable def cgRevealScore {I : Type*} [Fintype I] [LinearOrder I]
    (β : (i : I) → (cgRevealPrefix i → ℝ) → ℝ) (i : I) (w : I → ℝ) : ℝ :=
  w i*β i (fun j => w j)

theorem cg_protocol_reveal_score_cross_lt {I : Type*} [Fintype I] [LinearOrder I]
    (P : Measure ℝ) [IsProbabilityMeasure P] (hμ : (∫ x,x ∂P)=0)
    (β : (i : I) → (cgRevealPrefix i → ℝ) → ℝ) (hβ : ∀ i, Measurable (β i))
    {i j : I} (hij : i < j) :
    (∫ w : I → ℝ,cgRevealScore β i w*cgRevealScore β j w ∂Measure.pi (fun _ => P)) = 0 := by
  let T := cgRevealPrefix j
  have hn : j ∉ T := fun h => (lt_irrefl j) (cg_protocol_prefix_mem.mp h)
  let e (a : cgRevealPrefix i) : T := ⟨a.val,
    cg_protocol_prefix_mem.mpr ((cg_protocol_prefix_mem.mp a.property).trans hij)⟩
  let i' : T := ⟨i,cg_protocol_prefix_mem.mpr hij⟩
  let G (q : T → ℝ) := q i' * β i (fun a => q (e a)) * β j q
  have hG : Measurable G :=
    ((measurable_pi_apply i').mul ((hβ i).comp
      (measurable_pi_lambda _ (fun a => measurable_pi_apply (e a))))).mul (hβ j)
  have H := cg_protocol_iid_singleton_factor P j T hn id G measurable_id hG
  change _ = (∫ x,x ∂P) * _ at H
  rw [hμ,zero_mul] at H
  convert H using 1
  apply integral_congr_ae
  filter_upwards [] with w
  unfold cgRevealScore G
  simp only [id_eq]
  ring

theorem cg_protocol_reveal_score_cross {I : Type*} [Fintype I] [LinearOrder I]
    (P : Measure ℝ) [IsProbabilityMeasure P] (hμ : (∫ x,x ∂P)=0)
    (β : (i : I) → (cgRevealPrefix i → ℝ) → ℝ) (hβ : ∀ i, Measurable (β i))
    {i j : I} (hij : i ≠ j) :
    (∫ w : I → ℝ,cgRevealScore β i w*cgRevealScore β j w ∂Measure.pi (fun _ => P)) = 0 := by
  rcases lt_or_gt_of_ne hij with h|h
  · exact cg_protocol_reveal_score_cross_lt P hμ β hβ h
  · simpa only [mul_comm] using cg_protocol_reveal_score_cross_lt P hμ β hβ h

theorem cg_protocol_reveal_score_second {I : Type*} [Fintype I] [LinearOrder I]
    (P : Measure ℝ) [IsProbabilityMeasure P]
    (β : (i : I) → (cgRevealPrefix i → ℝ) → ℝ) (hβ : ∀ i, Measurable (β i)) (i : I) :
    (∫ w : I → ℝ,(cgRevealScore β i w)^2 ∂Measure.pi (fun _ => P)) =
       (∫ x,x^2 ∂P)*(∫ w : I → ℝ,(β i (fun j => w j))^2 ∂Measure.pi (fun _ => P)) := by
  let T := cgRevealPrefix i
  have hn : i ∉ T := fun h => (lt_irrefl i) (cg_protocol_prefix_mem.mp h)
  let G (q : T → ℝ) := (β i q)^2
  have hG : Measurable G := (hβ i).pow_const 2
  have H := cg_protocol_iid_singleton_factor P i T hn (fun x => x^2) G
    (measurable_id.pow_const 2) hG
  simpa only [cgRevealScore,mul_pow,G,T] using H

theorem cg_protocol_gaussian_reveal_scores {I : Type*} [Fintype I] [LinearOrder I]
    (β : (i : I) → (cgRevealPrefix i → ℝ) → ℝ) (hβ : ∀ i, Measurable (β i)) :
    let P := Measure.pi (fun _ : I => gaussianReal 0 1)
    (∀ i j, i ≠ j → (∫ w,cgRevealScore β i w*cgRevealScore β j w ∂P)=0) ∧
    ∀ i, (∫ w,(cgRevealScore β i w)^2 ∂P) = ∫ w,(β i (fun j => w j))^2 ∂P := by
  intro P
  refine ⟨fun i j h => cg_protocol_reveal_score_cross (gaussianReal 0 1)
    (by simp) β hβ h,?_⟩
  intro i
  have H := cg_protocol_reveal_score_second (gaussianReal 0 1) β hβ i
  have Hv : (∫ x : ℝ,x^2 ∂gaussianReal 0 1) = 1 := by
    rw [← variance_of_integral_eq_zero (X := (fun x : ℝ => x)) measurable_id.aemeasurable (by simp)]
    simp
  rw [Hv,one_mul] at H
  exact H

end CondGeoVerif

end CGSource59

-- CGAugmentationBudget
section CGSource60

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace CondGeoVerif

theorem cg_protocol_inner_budget {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : I → E) (Y : E) (B τ : ℝ) (hB : 0 < B) (hτ : 0 < τ)
    (horth : ∀ i j, i ≠ j → ⟪S i,S j⟫ = 0)
    (hbound : ∀ i, ‖S i‖ ≤ B) (hscore : ∀ i, τ ≤ ⟪S i,Y⟫) :
    (Fintype.card I : ℝ)*τ^2 ≤ B^2*‖Y‖^2 := by
  classical
  have hp (i : I) : 0 < ‖S i‖ := by
    apply norm_pos_iff.mpr
    intro he
    have H := hscore i
    rw [he,inner_zero_left] at H
    exact hτ.not_ge H
  let T (i : I) := ‖S i‖⁻¹ • S i
  have hT : Orthonormal ℝ T := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases h : i=j
    · subst j
      simp [T,real_inner_self_eq_norm_sq,norm_smul,abs_of_nonneg (inv_nonneg.mpr (hp i).le),(hp i).ne']
    · simp [T,real_inner_smul_left,real_inner_smul_right,horth i j h,h]
  have H := hT.sum_inner_products_le (s:=Finset.univ) Y
  have hx (i : I) : τ ≤ B * ‖⟪T i,Y⟫‖ := by
    have e : ⟪S i,Y⟫ = ‖S i‖*⟪T i,Y⟫ := by
      rw [show ⟪T i,Y⟫ = ‖S i‖⁻¹*⟪S i,Y⟫ by simp [T,real_inner_smul_left]]
      field_simp [(hp i).ne']
    calc
      _ ≤ ⟪S i,Y⟫ := hscore i
      _ ≤ ‖S i‖*‖⟪T i,Y⟫‖ := by
        rw [e]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg _)
  have hy (i : I) : τ^2 ≤ B^2*‖⟪T i,Y⟫‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hτ.le (hx i) 2
  calc
    _ = ∑ _ : I, τ^2 := by simp
    _ ≤ ∑ i : I, B^2*‖⟪T i,Y⟫‖^2 := Finset.sum_le_sum (fun i _ => hy i)
    _ = B^2 * (∑ i : I, ‖⟪T i,Y⟫‖^2) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left H (sq_nonneg _)

theorem cg_protocol_L2_inner_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫ = ∫ x,f x*g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

theorem cg_protocol_L2_budget {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (z : Ω → ℝ) (s : I → Ω → ℝ)
    (hz : MemLp z 2 μ) (hs : ∀ i,MemLp (s i) 2 μ)
    (B τ : ℝ) (hB : 0 < B) (hτ : 0 < τ)
    (horth : ∀ i j, i ≠ j → (∫ x,s i x*s j x ∂μ)=0)
    (hbound : ∀ i,(∫ x,(s i x)^2 ∂μ) ≤ B^2)
    (hscore : ∀ i, τ ≤ ∫ x,s i x*z x ∂μ) :
    (Fintype.card I : ℝ)*τ^2 ≤ B^2*(∫ x,(z x)^2 ∂μ) := by
  let v (i : I) := (hs i).toLp (s i)
  let Y := hz.toLp z
  have hN (i : I) : ‖v i‖^2 = ∫ x,(s i x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, cg_protocol_L2_inner_integral]
    simp only [pow_two]
  have hy : ‖Y‖^2 = ∫ x,(z x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,cg_protocol_L2_inner_integral]
    simp only [pow_two]
  rw [← hy]
  apply cg_protocol_inner_budget v Y B τ hB hτ
  · intro i j hij
    change ⟪(hs i).toLp (s i),(hs j).toLp (s j)⟫ = 0
    rw [cg_protocol_L2_inner_integral]
    exact horth i j hij
  · intro i
    apply (sq_le_sq₀ (norm_nonneg _) hB.le).mp
    rw [hN]
    exact hbound i
  · intro i
    change τ ≤ ⟪(hs i).toLp (s i),hz.toLp z⟫
    rw [cg_protocol_L2_inner_integral]
    exact hscore i

end CondGeoVerif
end CGSource60

-- CGGaussianFrameBudget
section CGSource61

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

theorem cg_protocol_gaussian_reveals_pi {d m : ℕ} (μ : Measure (Vec d × Bool))
    (hμ : GaussMarginal μ) (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m) :
    MeasurePreserving (fun p : Vec d × Bool => (revealed P p.1).ofLp)
      μ (Measure.pi (fun _ : Fin m => gaussianReal 0 1)) := by
  let G (p : Vec d × Bool) := revealed P p.1
  let L : Vec m → (Fin m → ℝ) := WithLp.ofLp
  let U : (Fin m → ℝ) → Vec m := WithLp.toLp 2
  have hG : Measurable G := (cg_matVec_continuous Pᵀ).measurable.comp measurable_fst
  have hL : Measurable L := (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ)).measurable
  have hU : Measurable U := (PiLp.continuous_toLp 2 _).measurable
  have qG : μ.map G = gauss m := by
    change μ.map (matVec Pᵀ ∘ Prod.fst) = _
    rw [← Measure.map_map (cg_matVec_continuous Pᵀ).measurable measurable_fst,
      show μ.map Prod.fst = gauss d from hμ]
    exact cg_gauss_frame_map hP
  have qU : (Measure.pi fun _ : Fin m => gaussianReal 0 1).map U = gauss m :=
    map_pi_eq_stdGaussian
  refine ⟨hL.comp hG,?_⟩
  change μ.map (L ∘ G) = _
  rw [← Measure.map_map hL hG,qG,← qU,Measure.map_map hL hU]
  rw [show L ∘ U = id from rfl, Measure.map_id]

theorem cg_protocol_reveal_score_measurable {I : Type*} [Fintype I] [LinearOrder I]
    (β : (i : I) → (cgRevealPrefix i → ℝ) → ℝ) (hβ : ∀ i, Measurable (β i)) (i : I) :
    Measurable (cgRevealScore β i) :=
  (measurable_pi_apply i).mul <|
    (hβ i).comp (measurable_pi_lambda _ (fun j => measurable_pi_apply j.val))

theorem cg_protocol_reveal_score_MemLp {I : Type*} [Fintype I] [LinearOrder I]
    (β : (i : I) → (cgRevealPrefix i → ℝ) → ℝ) (hβ : ∀ i, Measurable (β i))
    (B : ℝ) (hB : ∀ i a, |β i a| ≤ B) (i : I) :
    MemLp (cgRevealScore β i) 2 (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
  let M := (memLp_id_gaussianReal (μ:=0) (v:=1) 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i)
  apply M.of_le_mul (cg_protocol_reveal_score_measurable β hβ i).aestronglyMeasurable
  filter_upwards [] with w
  change ‖w i*β i (fun j => w j)‖ ≤ B*‖w i‖
  rw [norm_mul,Real.norm_eq_abs (β i _),mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB i _) (norm_nonneg _)

set_option maxHeartbeats 850000 in
theorem cg_protocol_gaussian_frame_selected_budget {d m : ℕ}
    (μ : Measure (Vec d × Bool)) [IsProbabilityMeasure μ] (hμ : GaussMarginal μ)
    (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m)
    (β : (i : Fin m) → (cgRevealPrefix i → ℝ) → ℝ) (hβ : ∀ i, Measurable (β i))
    (B τ : ℝ) (hB : 0 < B) (hτ : 0 < τ) (hval : ∀ i a, |β i a| ≤ B)
    (e : Vec d × Bool → ℝ) (he : Measurable e) (heb : ∀ p, |e p| ≤ 1) (S : Finset (Fin m)) :
    let score (i : Fin m) (p : Vec d × Bool) := cgRevealScore β i (revealed P p.1).ofLp
    (∀ i ∈ S, τ ≤ ∫ p, score i p*e p ∂μ) → (S.card:ℝ)*τ^2 ≤ B^2 := by
  intro score hsel
  let π := Measure.pi (fun _ : Fin m => gaussianReal 0 1)
  let F (p : Vec d × Bool) := (revealed P p.1).ofLp
  have hF : MeasurePreserving F μ π := cg_protocol_gaussian_reveals_pi μ hμ P hP
  have hπ : IsProbabilityMeasure π := by unfold π; infer_instance
  have hE : MemLp e 2 μ := by
    apply (memLp_const (1:ℝ)).of_le he.aestronglyMeasurable
    filter_upwards [] with p
    simpa [Real.norm_eq_abs] using heb p
  have hscore (i : Fin m) : MemLp (score i) 2 μ :=
    (cg_protocol_reveal_score_MemLp β hβ B hval i).comp_measurePreserving hF
  have move (h : (Fin m → ℝ) → ℝ) (hm : Measurable h) :
      (∫ p,h (F p) ∂μ) = ∫ w,h w ∂π := by
    rw [← integral_map hF.measurable.aemeasurable hm.aestronglyMeasurable,hF.map_eq]
  have H := cg_protocol_gaussian_reveal_scores β hβ
  have horth (i j : Fin m) (h : i ≠ j) : (∫ p,score i p*score j p ∂μ)=0 := by
    change (∫ p,(fun w => cgRevealScore β i w*cgRevealScore β j w) (F p) ∂μ)=0
    rw [move (fun w => cgRevealScore β i w*cgRevealScore β j w) ((cg_protocol_reveal_score_measurable β hβ i).mul
      (cg_protocol_reveal_score_measurable β hβ j))]
    exact H.1 i j h
  have hsize (i : Fin m) : (∫ p,(score i p)^2 ∂μ) ≤ B^2 := by
    change (∫ p,(fun w => (cgRevealScore β i w)^2) (F p) ∂μ) ≤ B^2
    rw [move _ ((cg_protocol_reveal_score_measurable β hβ i).pow_const 2),H.2 i]
    have hm : Measurable (fun w : Fin m → ℝ => (β i (fun j => w j))^2) :=
      ((hβ i).comp (measurable_pi_lambda _ (fun j => measurable_pi_apply j.val))).pow_const 2
    have HABS (w : Fin m → ℝ) : (β i (fun j => w j))^2 ≤ B^2 := by
      rw [← sq_abs (β i _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hval i _) 2
    have hi : Integrable (fun w : Fin m → ℝ => (β i (fun j => w j))^2) π :=
      Integrable.of_bound hm.aestronglyMeasurable (B^2) <| Filter.Eventually.of_forall
        (fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact HABS w)
    have ht := integral_mono hi (integrable_const (B^2) (μ:=π)) HABS
    simpa using ht
  have Hb := cg_protocol_L2_budget (I:=S) μ e (fun i => score i.val) hE
    (fun i => hscore i.val) B τ hB hτ
    (fun i j h => horth i.val j.val (fun k => h (Subtype.ext k)))
    (fun i => hsize i.val) (fun i => hsel i.val i.property)
  have he2 : Integrable (fun p => (e p)^2) μ :=
    Integrable.of_bound (he.pow_const 2).aestronglyMeasurable (1:ℝ) <| Filter.Eventually.of_forall
      (fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (e p),← one_pow 2]
        exact pow_le_pow_left₀ (abs_nonneg _) (heb p) 2)
  have hb : (∫ p,(e p)^2 ∂μ) ≤ 1 := by
    have HH := integral_mono he2 (integrable_const (1:ℝ) (μ:=μ)) (fun p => by
      have H' := pow_le_pow_left₀ (abs_nonneg _) (heb p) 2
      simpa only [sq_abs,one_pow] using H')
    simpa using HH
  rw [Fintype.card_coe] at Hb
  exact Hb.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (sq_nonneg B))

end CondGeoVerif
end CGSource61

-- CGAugmentationScoreBridge
section CGSource62

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

theorem cg_protocol_inner_resid_of_orthogonal {d m : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (v : Vec d) (hv : matVec Pᵀ v=0) (x : Vec d) :
    ⟪v,resid P x⟫ = ⟪v,x⟫ := by
  unfold resid
  have E : ⟪matVec Pᵀ v,matVec Pᵀ x⟫ = ⟪v,matVec P (matVec Pᵀ x)⟫ :=
    by simpa only [Matrix.transpose_transpose] using cg_matVec_adjoint Pᵀ v (matVec Pᵀ x)
  rw [inner_sub_right,← E,hv,inner_zero_left,sub_zero]

theorem cg_protocol_matrix_selected_score {d m k r : ℕ} (μ : Measure (Vec d × Bool))
    (hμ : GaussMarginal μ) (P : Matrix (Fin d) (Fin m) ℝ)
    (f : Vec k → Bool) (hf : Measurable f) (γ : Vec m → Vec r)
    (hγ : Measurable γ) (B : ℝ) (hB : ∀ u,‖γ u‖ ≤ B)
    (v : Vec d) (hv : matVec Pᵀ v=0) (j : Fin r) :
    ⟪v,cgMatrixColumn (vecStat μ f P γ) j⟫ =
      ∫ p, ⟪v,p.1⟫*γ (revealed P p.1) j*errInd f P p ∂μ := by
  have H (i : Fin d) : Integrable (fun p => matObs f P γ p i j) μ := by
    have H := cg_protocol_resid_coord_integrable μ hμ P i
    have hm := cg_protocol_param_matObs (fun _ : Vec d × Bool => P) id
      (fun _ _ => measurable_const) measurable_id f hf γ hγ i j
    apply (H.norm.const_mul B).mono' hm.aestronglyMeasurable
    filter_upwards [] with p
    have e : 0 ≤ errInd f P p ∧ errInd f P p ≤ 1 := cg_ind_bounds _
    change ‖resid P p.1 i * γ (revealed P p.1) j * errInd f P p‖ ≤ B*‖resid P p.1 i‖
    rw [norm_mul,norm_mul,Real.norm_of_nonneg e.1]
    have K := (PiLp.norm_apply_le (γ (revealed P p.1)) j).trans (hB _)
    calc
      _ ≤ ‖resid P p.1 i‖ * ‖γ (revealed P p.1) j‖ :=
        mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) e.2
      _ ≤ ‖resid P p.1 i‖*B := mul_le_mul_of_nonneg_left K (norm_nonneg _)
      _ = _ := mul_comm _ _
  calc
    _ = ∑ i : Fin d, v i * (∫ p,matObs f P γ p i j ∂μ) := by
      simp [PiLp.inner_apply,Real.inner_apply,cgMatrixColumn,vecStat,mul_comm]
    _ = ∫ p, ∑ i : Fin d,v i*matObs f P γ p i j ∂μ := by
      rw [integral_finset_sum _ (fun i _ => (H i).const_mul (v i))]
      simp_rw [integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with p
      rw [← cg_protocol_inner_resid_of_orthogonal P v hv]
      simp only [PiLp.inner_apply,Real.inner_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold matObs
      ring

def cgPrefixLast {m : ℕ} (j : Fin m) : cgRevealPrefix (Fin.last m) :=
  ⟨j.castSucc,cg_protocol_prefix_mem.mpr (by
    simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_last]
    exact j.isLt)⟩

noncomputable def cgLastProbeWeight {m r : ℕ} (γ : Vec m → Vec r) (j : Fin r)
    (u : cgRevealPrefix (Fin.last m) → ℝ) : ℝ :=
  γ (WithLp.toLp 2 (fun i => u (cgPrefixLast i))) j

theorem cg_protocol_last_probe_weight_measurable {m r : ℕ} (γ : Vec m → Vec r)
    (hγ : Measurable γ) (j : Fin r) :
    Measurable (cgLastProbeWeight γ j) := by
  apply (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) j).measurable.comp
  apply hγ.comp
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
    (measurable_pi_lambda _ (fun i => measurable_pi_apply (cgPrefixLast i)))

theorem cg_protocol_last_probe_weight_eval {d m r : ℕ}
    (P : Matrix (Fin d) (Fin m) ℝ) (v : Vec d) (x : Vec d) (γ : Vec m → Vec r) (j : Fin r) :
    cgLastProbeWeight γ j (fun a => revealed (cgAppendCol P v) x a) = γ (revealed P x) j := by
  unfold cgLastProbeWeight
  have E : WithLp.toLp 2 (fun i => revealed (cgAppendCol P v) x (cgPrefixLast i).val) =
      revealed P x := by
    ext i
    exact cg_protocol_matrix_append_old_coord P v x i
  rw [E]

end CondGeoVerif
end CGSource62

-- CGHistoricalPrefix
section CGSource63

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

def cgPrefixAt {M : ℕ} (i : Fin M) (j : Fin i.val) : cgRevealPrefix i :=
  ⟨⟨j.val,j.isLt.trans i.isLt⟩,cg_protocol_prefix_mem.mpr j.isLt⟩

noncomputable def cgHistoricalProbeWeight {M r : ℕ} (i : Fin M)
    (γ : Vec i.val → Vec r) (j : Fin r) (u : cgRevealPrefix i → ℝ) : ℝ :=
  γ (WithLp.toLp 2 (fun a => u (cgPrefixAt i a))) j

theorem cg_protocol_historical_weight_measurable {M r : ℕ} (i : Fin M)
    (γ : Vec i.val → Vec r) (hγ : Measurable γ) (j : Fin r) :
    Measurable (cgHistoricalProbeWeight i γ j) := by
  apply (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) j).measurable.comp
  apply hγ.comp
  exact (PiLp.continuous_toLp 2 (fun _ : Fin i.val => ℝ)).measurable.comp
    (measurable_pi_lambda _ (fun a => measurable_pi_apply (cgPrefixAt i a)))

theorem cg_protocol_historical_frame_score {d M r : ℕ}
    (i : Fin M) (Q : Matrix (Fin d) (Fin M) ℝ)
    (P : Matrix (Fin d) (Fin i.val) ℝ) (v : Vec d)
    (hP : ∀ a b, Q a (cgPrefixAt i b).val = P a b)
    (hv : ∀ a,Q a i = v a)
    (γ : Vec i.val → Vec r) (j : Fin r) (x : Vec d) :
    (revealed Q x i)*cgHistoricalProbeWeight i γ j (fun a => revealed Q x a) =
      ⟪v,x⟫ * γ (revealed P x) j := by
  have E : WithLp.toLp 2 (fun b => revealed Q x (cgPrefixAt i b).val) = revealed P x := by
    ext b
    change (∑ a,Q a (cgPrefixAt i b).val*x a) = ∑ a,P a b*x a
    simp_rw [hP]
  have F : revealed Q x i = ⟪v,x⟫ := by
    change (∑ a,Q a i*x a) = _
    simp [PiLp.inner_apply,hv,mul_comm]
  unfold cgHistoricalProbeWeight
  rw [E,F]

theorem cg_protocol_historical_matrix_signal {d M k r : ℕ}
    (μ : Measure (Vec d × Bool)) (hμ : GaussMarginal μ)
    (i : Fin M) (Q : Matrix (Fin d) (Fin M) ℝ)
    (P : Matrix (Fin d) (Fin i.val) ℝ) (v : Vec d)
    (hP : ∀ a b, Q a (cgPrefixAt i b).val = P a b)
    (hv : ∀ a,Q a i = v a) (horth : matVec Pᵀ v=0)
    (f : Vec k → Bool) (hf : Measurable f)
    (γ : Vec i.val → Vec r) (hγ : Measurable γ) (B : ℝ) (hB : ∀ u,‖γ u‖ ≤ B)
    (j : Fin r) :
    ⟪v,cgMatrixColumn (vecStat μ f P γ) j⟫ =
      ∫ p,(revealed Q p.1 i)*cgHistoricalProbeWeight i γ j (fun a => revealed Q p.1 a)*
        errInd f P p ∂μ := by
  rw [cg_protocol_matrix_selected_score μ hμ P f hf γ hγ B hB v horth]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [cg_protocol_historical_frame_score i Q P v hP hv γ j (p.1)]

end CondGeoVerif
end CGSource63

-- CGAnchorFrame
section CGSource64

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

theorem cg_protocol_anchor_frame_apply {d m k : ℕ} (h : k ≤ m)
    (P : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (j : Fin k) :
    (P*coordFrame m k) i j = P i (Fin.castLE h j) := by
  let a := Fin.castLE h j
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single a ?_ ?_).trans ?_
  · intro l _ hl
    have H : l.val ≠ j.val := by
      intro he
      apply hl
      apply Fin.ext
      exact he
    simp [coordFrame,H]
  · simp
  · simp [coordFrame,a]

theorem cg_protocol_append_anchor {d m k : ℕ} (h : k ≤ m)
    (P : Matrix (Fin d) (Fin m) ℝ) (v : Vec d) :
    cgAppendCol P v * coordFrame (m+1) k = P * coordFrame m k := by
  ext i j
  rw [cg_protocol_anchor_frame_apply (h.trans (Nat.le_succ m)),cg_protocol_anchor_frame_apply h]
  have E : Fin.castLE (h.trans (Nat.le_succ m)) j = (Fin.castLE h j).castSucc := rfl
  rw [E,cg_protocol_append_col_old]

theorem cg_protocol_anchor_error_stable {d m m' k : ℕ}
    (P : Matrix (Fin d) (Fin m) ℝ) (P' : Matrix (Fin d) (Fin m') ℝ)
    (f : Vec k → Bool) (h : P*coordFrame m k = P'*coordFrame m' k) (p : Vec d × Bool) :
    errInd f P p = errInd f P' p := by
  rw [cg_protocol_err_as_base,cg_protocol_err_as_base,h]

end CondGeoVerif
end CGSource64

-- CGMeasurableDirection
section CGSource65

open MeasureTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace
namespace CondGeoVerif

theorem cg_protocol_max_column_measurable {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    (hr : 0 < r) (W : Ω → Matrix (Fin d) (Fin r) ℝ)
    (hW : ∀ j, Measurable (fun ω => cgMatrixColumn (W ω) j)) :
    ∃ (j : Ω → Fin r) (v : Ω → Vec d), Measurable j ∧ Measurable v ∧
      ∀ ω, 0 < frob (W ω) →
        ‖v ω‖ = 1 ∧ frob (W ω) ≤ Real.sqrt r*⟪v ω,cgMatrixColumn (W ω) (j ω)⟫ := by
  letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let U := (Finset.univ : Finset (Fin r))
  let T (j : Fin r) (ω : Ω) : ℝ := -‖cgMatrixColumn (W ω) j‖
  obtain ⟨c,hc,_,hm⟩ := cg_measurable_finset_argmin U Finset.univ_nonempty T
    (fun j _ => (hW j).norm.neg)
  let j (ω : Ω) : Fin r := (c ω).val
  have hj : Measurable j := measurable_subtype_coe.comp hc
  let z (ω : Ω) := cgMatrixColumn (W ω) (j ω)
  have hz : Measurable z := by
    have H : Measurable (fun p : Fin r × Ω => cgMatrixColumn (W p.2) p.1) :=
      measurable_from_prod_countable_right hW
    exact H.comp (hj.prodMk measurable_id)
  let v (ω : Ω) := ‖z ω‖⁻¹ • z ω
  refine ⟨j,v,hj,hz.norm.inv.smul hz,fun ω hpos => ?_⟩
  have hmax (i : Fin r) : ‖cgMatrixColumn (W ω) i‖ ≤ ‖z ω‖ := by
    simpa [T,z,j] using hm ω i (Finset.mem_univ _)
  have hf : frob (W ω) ≤ Real.sqrt r*‖z ω‖ := by
    apply (sq_le_sq₀ (by unfold frob; positivity) (by positivity)).mp
    rw [cg_protocol_matrix_column_squares,mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _ : Fin r, ‖z ω‖^2 :=
        Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hmax i) 2)
      _ = _ := by simp
  have hp : 0 < ‖z ω‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) ?_
    intro h
    rw [← h,mul_zero] at hf
    exact hpos.not_ge hf
  have hv : ‖v ω‖=1 := by
    simp [v,norm_smul,abs_of_nonneg (inv_nonneg.mpr hp.le),hp.ne']
  have hi : ⟪v ω,z ω⟫=‖z ω‖ := by
    simp only [v,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [hp.ne']
    <;> ring
  exact ⟨hv,hi.symm ▸ hf⟩

end CondGeoVerif
end CGSource65

-- CGIntermediateFrameSpace
section CGSource66

open Module ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace
namespace CondGeoVerif

theorem cg_protocol_intermediate_finrank {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (S V : Submodule ℝ E)
    (hSV : S ≤ V) (r : ℕ) (hs : finrank ℝ S ≤ r) (hv : r ≤ finrank ℝ V) :
    ∃ U : Submodule ℝ E, S ≤ U ∧ U ≤ V ∧ finrank ℝ U = r := by
  classical
  have H (g : ℕ) (A : Submodule ℝ E) (hAV : A ≤ V) (ha : finrank ℝ A ≤ r)
      (hg : g = r-finrank ℝ A) :
      ∃ U : Submodule ℝ E, A ≤ U ∧ U ≤ V ∧ finrank ℝ U = r := by
    induction g using Nat.strong_induction_on generalizing A with
    | h g IH =>
      by_cases he : finrank ℝ A=r
      · exact ⟨A,le_rfl,hAV,he⟩
      have hlt : finrank ℝ A < r := lt_of_le_of_ne ha he
      have hne : ¬ V ≤ A := by
        intro hr
        have K := Submodule.finrank_mono hr
        omega
      obtain ⟨v,hvV,hvA⟩ : ∃ v, v ∈ V ∧ v ∉ A := by
        by_contra! h
        exact hne h
      let B := A ⊔ Submodule.span ℝ ({v} : Set E)
      have hBV : B ≤ V := sup_le hAV (Submodule.span_le.mpr (by simpa using hvV))
      have hBr : finrank ℝ B = finrank ℝ A+1 := Submodule.finrank_sup_span_singleton hvA
      have hb : finrank ℝ B ≤ r := by omega
      obtain ⟨U,hBU,hUV,hU⟩ := IH (r-finrank ℝ B) (by omega) B hBV hb rfl
      exact ⟨U, le_sup_left.trans hBU,hUV,hU⟩
  exact H _ S hSV hs rfl

theorem cg_protocol_matrix_of_subspace {d r : ℕ} (S : Submodule ℝ (Vec d))
    (hS : finrank ℝ S = r) :
    ∃ N : Matrix (Fin d) (Fin r) ℝ, N ∈ stiefel d r ∧
      LinearMap.range N.toEuclideanLin = S := by
  classical
  let b : OrthonormalBasis (Fin r) ℝ S :=
    (stdOrthonormalBasis ℝ S).reindex (finCongr hS)
  let N : Matrix (Fin d) (Fin r) ℝ := fun i j => ((b j : S) : Vec d) i
  have hN : N ∈ stiefel d r := by
    change Nᵀ*N=1
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    have E := (orthonormal_iff_ite.mp b.orthonormal) i j
    change ⟪((b i : S) : Vec d),((b j : S) : Vec d)⟫ = _ at E
    change (∑ a : Fin d, ((b i : S) : Vec d) a * ((b j : S) : Vec d) a) = _
    simpa [PiLp.inner_apply,Real.inner_apply,mul_comm] using E
  refine ⟨N,hN,?_⟩
  have H (x : Vec r) : N.toEuclideanLin x = ∑ j : Fin r, x j • ((b j : S) : Vec d) := by
    ext i
    change (∑ j,N i j*x j) = _
    simp [N,mul_comm]
  apply le_antisymm
  · intro y hy
    obtain ⟨x,rfl⟩ := hy
    rw [H]
    exact S.sum_mem (fun j _ => S.smul_mem (x j) (b j).property)
  · intro y hy
    let x := b.repr ⟨y,hy⟩
    refine ⟨x,?_⟩
    rw [H]
    have E := b.sum_repr (⟨y,hy⟩ : S)
    simpa only [x,Submodule.coe_sum,Submodule.coe_smul] using congrArg (fun z : S => (z : Vec d)) E

end CondGeoVerif
end CGSource66

-- CGComparatorDecomposition
section CGSource67

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel Module
open scoped Matrix RealInnerProductSpace
namespace CondGeoVerif

theorem cg_protocol_matrix_one_action {d : ℕ} (x : Vec d) :
    matVec (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by simp [matVec]

set_option maxHeartbeats 850000 in
theorem cg_protocol_comparator_decomposition {d m k : ℕ}
    (P : Matrix (Fin d) (Fin m) ℝ) (W : Matrix (Fin d) (Fin k) ℝ)
    (hP : P ∈ stiefel d m) (hW : W ∈ stiefel d k) :
    let r := min k (d-m)
    ∃ (N : Matrix (Fin d) (Fin r) ℝ) (C : Matrix (Fin m) (Fin k) ℝ)
      (R : Matrix (Fin r) (Fin k) ℝ),
      N ∈ stiefel d r ∧ Pᵀ*N=0 ∧ W=P*C+N*R ∧ Cᵀ*C+Rᵀ*R=1 := by
  intro r
  let Q : Matrix (Fin d) (Fin d) ℝ := 1-P*Pᵀ
  let F : Vec d →ₗ[ℝ] Vec m := Pᵀ.toEuclideanLin
  let A : Vec k →ₗ[ℝ] Vec d := (Q*W).toEuclideanLin
  let V := LinearMap.ker F
  let S := LinearMap.range A
  have hPP : Pᵀ*P=1 := hP
  have hQ : Pᵀ*Q=0 := (cg_protocol_stiefel_residual_algebra P hP).2.2
  have hF : Function.Surjective F := by
    intro x
    refine ⟨matVec P x,?_⟩
    change matVec Pᵀ (matVec P x)=x
    rw [cg_matVec_mul,hPP,cg_protocol_matrix_one_action]
  have hdim : finrank ℝ V = d-m := by
    have H := F.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hF,finrank_top] at H
    rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at H
    change m + finrank ℝ V = d at H
    omega
  have hSV : S ≤ V := by
    intro z hz
    obtain ⟨u,rfl⟩ := hz
    change matVec Pᵀ (matVec (Q*W) u)=0
    rw [cg_matVec_mul,← Matrix.mul_assoc,hQ,Matrix.zero_mul,cg_protocol_matVec_zero_matrix]
  have hrV : r ≤ finrank ℝ V := by rw [hdim]; exact min_le_right _ _
  have hs : finrank ℝ S ≤ r := by
    apply le_min
    · have H := A.finrank_range_le
      rw [finrank_euclideanSpace_fin] at H
      exact H
    · rw [← hdim]; exact Submodule.finrank_mono hSV
  obtain ⟨U,hSU,hUV,hU⟩ := cg_protocol_intermediate_finrank S V hSV r hs hrV
  obtain ⟨N,hN,hNU⟩ := cg_protocol_matrix_of_subspace U hU
  have hNN : Nᵀ*N=1 := hN
  have hPN : Pᵀ*N=0 := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    change matVec (Pᵀ*N) x = matVec 0 x
    rw [← cg_matVec_mul,cg_protocol_matVec_zero_matrix]
    have H : matVec N x ∈ LinearMap.range N.toEuclideanLin := ⟨x,rfl⟩
    rw [hNU] at H
    exact hUV H
  have hproj : N*Nᵀ*(Q*W)=Q*W := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    change matVec (N*Nᵀ*(Q*W)) x = matVec (Q*W) x
    have H : matVec (Q*W) x ∈ U := hSU (show A x ∈ S from ⟨x,rfl⟩)
    rw [← hNU] at H
    obtain ⟨u,hu⟩ := H
    change matVec N u = matVec (Q*W) x at hu
    rw [← cg_matVec_mul,← hu,cg_matVec_mul (N*Nᵀ) N u,Matrix.mul_assoc,hNN,Matrix.mul_one]
  let C := Pᵀ*W
  let R := Nᵀ*W
  have hR : Nᵀ*Q=Nᵀ := by
    unfold Q
    have hNP := congrArg Matrix.transpose hPN
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] at hNP
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hNP,Matrix.zero_mul,sub_zero]
  have hD : W=P*C+N*R := by
    have H : N*R=Q*W := by
      change N*(Nᵀ*W)=Q*W
      rw [← hR,Matrix.mul_assoc Nᵀ Q W,← Matrix.mul_assoc]
      exact hproj
    rw [H]
    unfold C Q
    rw [← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul]
    abel
  refine ⟨N,C,R,hN,hPN,hD,?_⟩
  have hWW : Wᵀ*W=1 := hW
  calc
    _ = Wᵀ*(P*C+N*R) := by simp only [C,R,Matrix.transpose_mul,
      Matrix.transpose_transpose,Matrix.mul_add,Matrix.mul_assoc]
    _ = 1 := by rw [← hD,hWW]

end CondGeoVerif
end CGSource67

-- CGCoupling
section CGSource68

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

end CGSource68

-- CGModulus
section CGSource69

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

end CGSource69

-- CGExactA3
section CGSource70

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


end CGSource70

-- CGProjectionNet
section CGSource71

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

end CGSource71

-- CGFiniteComparatorProbes
section CGSource72

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace
namespace CondGeoVerif

theorem cg_protocol_matrix_column_mul {d m r : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (j : Fin r) :
    cgMatrixColumn (P*W) j = matVec P (cgMatrixColumn W j) := by
  ext i
  rfl

theorem cg_protocol_frob_mul_stiefel {d m r : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (hP : P ∈ stiefel d m) :
    frob (P*W) = frob W := by
  apply (sq_eq_sq₀ (by unfold frob; positivity) (by unfold frob; positivity)).mp
  rw [cg_protocol_matrix_column_squares,cg_protocol_matrix_column_squares]
  simp_rw [cg_protocol_matrix_column_mul,cg_norm_frame hP]

theorem cg_protocol_join_mul_stack {d m r k : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin d) (Fin r) ℝ) (C : Matrix (Fin m) (Fin k) ℝ)
    (R : Matrix (Fin r) (Fin k) ℝ) :
    cg_joinFrames P N * cgStackRows C R = P*C+N*R := by
  ext i j
  simp [cg_joinFrames,cgStackRows,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_add]

def cgTopRows {m r k : ℕ} (Z : Matrix (Fin (m+r)) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  fun i j => Z (Fin.castAdd r i) j

def cgBottomRows {m r k : ℕ} (Z : Matrix (Fin (m+r)) (Fin k) ℝ) : Matrix (Fin r) (Fin k) ℝ :=
  fun i j => Z (Fin.natAdd m i) j

theorem cg_protocol_stack_top_bottom {m r k : ℕ} (Z : Matrix (Fin (m+r)) (Fin k) ℝ) :
    cgStackRows (cgTopRows (m:=m) (r:=r) Z) (cgBottomRows (m:=m) (r:=r) Z) = Z := by
  ext i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp [cgStackRows,cgTopRows]
  · simp [cgStackRows,cgBottomRows]

theorem cg_protocol_stiefel_mul {d m k : ℕ} (P : Matrix (Fin d) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin k) ℝ) (hP : P ∈ stiefel d m) (hC : C ∈ stiefel m k) :
    P*C ∈ stiefel d k := by
  have E : Pᵀ*P=1 := hP
  have H : Cᵀ*C=1 := hC
  change (P*C)ᵀ*(P*C)=1
  rw [Matrix.transpose_mul,Matrix.mul_assoc Cᵀ Pᵀ (P*C),
    ← Matrix.mul_assoc Pᵀ P C,E,Matrix.one_mul,H]

set_option maxHeartbeats 850000 in
theorem cg_protocol_finite_comparator_probes {k : ℕ} (F : Finset (Vec k → Bool))
    (hf : ∀ g ∈ F,Measurable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d m : ℕ,
      let r := min k (d-m)
      ∃ T : Finset (Matrix (Fin (m+r)) (Fin k) ℝ),
        (↑T : Set _) ⊆ stiefel (m+r) k ∧ (T.card : ℝ) ≤ C^((m+r)*k) ∧
        ∀ g ∈ F, ∀ P : Matrix (Fin d) (Fin m) ℝ, P ∈ stiefel d m →
          ∀ W : Matrix (Fin d) (Fin k) ℝ, W ∈ stiefel d k →
          ∃ Z ∈ T, ∃ N : Matrix (Fin d) (Fin r) ℝ, N ∈ stiefel d r ∧ Pᵀ*N=0 ∧
            cgDisagreement (frameRule g W) (frameRule g
              (P*cgTopRows (m:=m) (r:=r) Z+N*cgBottomRows (m:=m) (r:=r) Z)) ≤ ε := by
  obtain ⟨ρ,hρ,hsmall⟩ := cg_finite_family_scale F hf hε
  refine ⟨(Real.sqrt k+ρ/2)/(ρ/2),(le_div_iff₀ (by positivity)).mpr
    (by linarith [Real.sqrt_nonneg (k:ℝ)]),?_⟩
  intro d m r
  obtain ⟨T,hT,hcover,hnum⟩ := cg_stiefel_finite_net (m+r) k hρ
  refine ⟨T,hT,hnum,?_⟩
  intro g hg P hP W hW
  obtain ⟨N,C,R,hN,hPN,hD,hGram⟩ := cg_protocol_comparator_decomposition P W hP hW
  let Q := cg_joinFrames P N
  let Z₀ := cgStackRows C R
  have hQ : Q ∈ stiefel d (m+r) := cg_protocol_join_gram P N hP hN hPN
  have hZ₀ : Z₀ ∈ stiefel (m+r) k := by
    change (cgStackRows C R)ᵀ*(cgStackRows C R)=1
    rw [cg_protocol_stack_gram,hGram]
  obtain ⟨Z,hZ,hnear⟩ := hcover Z₀ hZ₀
  refine ⟨Z,hZ,N,hN,hPN,?_⟩
  have hW0 : W = Q*Z₀ := hD.trans (cg_protocol_join_mul_stack P N C R).symm
  have hTarget : P*cgTopRows (m:=m) (r:=r) Z + N*cgBottomRows (m:=m) (r:=r) Z = Q*Z := by
    rw [← cg_protocol_join_mul_stack,cg_protocol_stack_top_bottom]
  rw [hTarget]
  refine hsmall g hg d W hW (Q*Z) (cg_protocol_stiefel_mul Q Z hQ (hT hZ)) ?_
  rw [hW0, ← Matrix.mul_sub, cg_protocol_frob_mul_stiefel Q (Z₀-Z) hQ]
  exact hnear

end CondGeoVerif
end CGSource72

-- CGMeasurableFrameFill
section CGSource73

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

theorem cg_protocol_matrix_frob_pos {d r : ℕ} (W : Matrix (Fin d) (Fin r) ℝ) (hW : W ≠ 0) :
    0 < frob W := by
  by_contra! h
  have H : frob W = 0 := le_antisymm h (by unfold frob; positivity)
  have he : ‖cgFlatten W‖=0 := (cg_protocol_matrix_flat_norm W).trans H
  have h0 := norm_eq_zero.mp he
  apply hW
  ext i j
  let z := (finProdFinEquiv : Fin d × Fin r ≃ Fin (d*r)) (i,j)
  have hz := congrArg (fun x : Vec (d*r) => x z) h0
  change W (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2=0 at hz
  simpa only [z,Equiv.symm_apply_apply,Prod.fst,Prod.snd,Matrix.zero_apply] using hz

theorem cg_protocol_frame_complement_pos {d m : ℕ} (h : m < d)
    (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m) :
    0 < frob (1-P*Pᵀ) := by
  apply cg_protocol_matrix_frob_pos
  intro he
  have E : P*Pᵀ=1 := (sub_eq_zero.mp he).symm
  have F : Pᵀ*P=1 := hP
  have H := Matrix.trace_mul_comm P Pᵀ
  rw [E,F] at H
  have hh : (d:ℝ)=m := by simpa using H
  exact h.ne (by exact_mod_cast hh.symm)

theorem cg_protocol_measurable_frame_fill {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (h : m < d) (P : Ω → Matrix (Fin d) (Fin m) ℝ)
    (hP : ∀ i j,Measurable (fun ω => P ω i j)) (hs : ∀ ω,P ω ∈ stiefel d m) :
    ∃ v : Ω → Vec d, Measurable v ∧ ∀ ω, ‖v ω‖=1 ∧ matVec (P ω)ᵀ (v ω)=0 := by
  let W (ω : Ω) : Matrix (Fin d) (Fin d) ℝ := 1-P ω*(P ω)ᵀ
  have hw (j : Fin d) : Measurable (fun ω => cgMatrixColumn (W ω) j) := by
    apply (PiLp.continuous_toLp 2 (fun _:Fin d => ℝ)).measurable.comp
    apply measurable_pi_lambda
    intro i
    change Measurable (fun ω => (1:Matrix (Fin d) (Fin d) ℝ) i j - ∑ l,P ω i l*P ω j l)
    exact measurable_const.sub (Finset.measurable_sum _ fun l _ => (hP i l).mul (hP j l))
  -- Use the measurable maximizing column itself so its membership in the complement is exact.
  let U := (Finset.univ : Finset (Fin d))
  haveI : Nonempty (Fin d) := ⟨⟨0,Nat.zero_lt_of_lt h⟩⟩
  let T (j : Fin d) (ω : Ω) := -‖cgMatrixColumn (W ω) j‖
  obtain ⟨j,hj,_,hmax⟩ := cg_measurable_finset_argmin U Finset.univ_nonempty T
    (fun j _ => (hw j).norm.neg)
  let c (ω : Ω) := cgMatrixColumn (W ω) (j ω).val
  have hc : Measurable c := by
    have H : Measurable (fun p : Fin d × Ω => cgMatrixColumn (W p.2) p.1) :=
      measurable_from_prod_countable_right hw
    exact H.comp ((measurable_subtype_coe.comp hj).prodMk measurable_id)
  let v (ω : Ω) := ‖c ω‖⁻¹ • c ω
  refine ⟨v,hc.norm.inv.smul hc,fun ω => ?_⟩
  have hpos : 0 < ‖c ω‖ := by
    by_contra! H
    have H0 : ‖c ω‖=0 := le_antisymm H (norm_nonneg _)
    have Hmax (l : Fin d) : ‖cgMatrixColumn (W ω) l‖=0 := by
      have K : ‖cgMatrixColumn (W ω) l‖ ≤ ‖c ω‖ := by
        simpa [T,c] using hmax ω l (Finset.mem_univ _)
      exact le_antisymm (K.trans H) (norm_nonneg _)
    have EQ : W ω=0 := by
      ext a b
      have K := congrArg (fun z : Vec d => z a) (norm_eq_zero.mp (Hmax b))
      exact K
    have K := cg_protocol_frame_complement_pos h (P ω) (hs ω)
    change 0 < frob (W ω) at K
    simp [EQ,frob] at K
  constructor
  · simp [v,norm_smul,hpos.ne']
  · have H : (P ω)ᵀ * W ω=0 := (cg_protocol_stiefel_residual_algebra (P ω) (hs ω)).2.2
    have q := congrArg (fun R : Matrix (Fin m) (Fin d) ℝ => cgMatrixColumn R (j ω).val) H
    have qe : matVec (P ω)ᵀ (c ω)=0 := by
      rw [cg_protocol_matrix_column_mul] at q
      exact q
    change (P ω)ᵀ.toEuclideanLin (‖c ω‖⁻¹ • c ω) = 0
    rw [map_smul]
    change ‖c ω‖⁻¹ • matVec (P ω)ᵀ (c ω)=0
    rw [qe,smul_zero]

end CondGeoVerif
end CGSource73

-- CGAugmentationStage
section CGSource74

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace
namespace CondGeoVerif

theorem cg_protocol_matrix_frob_sub_symm {d r : ℕ} (A W : Matrix (Fin d) (Fin r) ℝ) :
    frob (A-W) = frob (W-A) := by
  unfold frob
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply]
  ring

theorem cg_protocol_matrix_frob_add_le {d r : ℕ} (A W : Matrix (Fin d) (Fin r) ℝ) :
    frob (A+W) ≤ frob A+frob W := by
  have E : cgFlatten (A+W) = cgFlatten A+cgFlatten W := by
    ext i
    rfl
  rw [← cg_protocol_matrix_flat_norm,← cg_protocol_matrix_flat_norm A,
    ← cg_protocol_matrix_flat_norm W,E]
  exact norm_add_le _ _

theorem cg_protocol_frob_approx_le {d r : ℕ} (A W : Matrix (Fin d) (Fin r) ℝ) :
    frob W ≤ frob A+frob (A-W) := by
  have h := cg_protocol_matrix_frob_add_le A (W-A)
  rw [add_sub_cancel,← cg_protocol_matrix_frob_sub_symm A W] at h
  exact h

theorem cg_protocol_matrix_augmentation_stage {I : Type*} [Fintype I] [Nonempty I]
    {d m r : ℕ} (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m)
    (A W : I → Matrix (Fin d) (Fin r) ℝ)
    (orth : ∀ i,Pᵀ*A i=0) (t ξ : ℝ) (ht : 0 < t) (hξ : 0 ≤ ξ)
    (close : ∀ i,frob (A i - W i) ≤ ξ) :
    (∀ i,frob (W i) ≤ t+ξ) ∨
    (∃ (i : I) (j : Fin r) (v : Vec d), ‖v‖=1 ∧ matVec Pᵀ v=0 ∧
      cgAppendCol P v ∈ stiefel d (m+1) ∧
      t/Real.sqrt r-ξ < ⟪v,cgMatrixColumn (W i) j⟫) := by
  classical
  by_cases hr : r=0
  · subst r
    left
    intro i
    simpa [frob] using (add_nonneg ht.le hξ)
  have hrp : 0 < r := Nat.pos_of_ne_zero hr
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset I)
    (fun i => frob (A i)) Finset.univ_nonempty
  by_cases h : frob (A i) ≤ t
  · left
    intro j
    exact (cg_protocol_frob_approx_le (A j) (W j)).trans
      (add_le_add ((hmax j (Finset.mem_univ _)).trans h) (close j))
  · right
    have H := lt_of_not_ge h
    obtain ⟨j,v,hn,hPN,hv⟩ :=
      cg_protocol_matrix_stable_augmentation P (A i) (W i) hrp (orth i) (ht.trans H)
    have hp : 0 < Real.sqrt (r:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hrp)
    have Hτ := div_lt_div_of_pos_right H hp
    exact ⟨i,j,v,hn,hPN,cg_protocol_matrix_append_stiefel P hP v hn hPN,
       (by linarith only [Hτ,hv,close i])⟩

end CondGeoVerif
end CGSource74

-- CGMeasurableProbeChoice
section CGSource75

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

theorem cg_protocol_matrix_frob_measurable {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    (A : Ω → Matrix (Fin d) (Fin r) ℝ) (hA : ∀ i j,Measurable (fun ω => A ω i j)) :
    Measurable (fun ω => frob (A ω)) :=
  Real.continuous_sqrt.measurable.comp <| Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => (hA i j).pow_const 2

theorem cg_protocol_measurable_probe_choice {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype I] [Nonempty I] {d r : ℕ}
    (A : I → Ω → Matrix (Fin d) (Fin r) ℝ)
    (hA : ∀ i x y, Measurable (fun ω => A i ω x y)) :
    ∃ choice : Ω → I, Measurable choice ∧
      (∀ a b,Measurable (fun ω => A (choice ω) ω a b)) ∧
      ∀ ω i, frob (A i ω) ≤ frob (A (choice ω) ω) := by
  let T (i : I) (ω : Ω) : ℝ := -frob (A i ω)
  obtain ⟨pick,hpick,_,hm⟩ := cg_measurable_finset_argmin (Finset.univ : Finset I)
    Finset.univ_nonempty T (fun i _ => (cg_protocol_matrix_frob_measurable (A i) (hA i)).neg)
  let c (ω : Ω) : I := (pick ω).val
  have hc : Measurable c := measurable_subtype_coe.comp hpick
  refine ⟨c,hc,fun a b => ?_,fun ω i => ?_⟩
  · have H : Measurable (fun p : I × Ω => A p.1 p.2 a b) :=
      measurable_from_prod_countable_right (fun i => hA i a b)
    exact H.comp (hc.prodMk measurable_id)
  · simpa only [T,c,neg_le_neg_iff] using hm ω i (Finset.mem_univ _)

theorem cg_protocol_measurable_augmentation_choice {Ω I : Type*}
    [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] {d r : ℕ} (hr : 0 < r)
    (A : I → Ω → Matrix (Fin d) (Fin r) ℝ)
    (hA : ∀ i x y, Measurable (fun ω => A i ω x y)) :
    ∃ (i : Ω → I) (j : Ω → Fin r) (v : Ω → Vec d),
      Measurable i ∧ Measurable j ∧ Measurable v ∧
      (∀ ω a, frob (A a ω) ≤ frob (A (i ω) ω)) ∧
      ∀ ω, 0 < frob (A (i ω) ω) →
        ‖v ω‖ = 1 ∧ frob (A (i ω) ω) ≤ Real.sqrt r*⟪v ω,cgMatrixColumn (A (i ω) ω) (j ω)⟫ := by
  obtain ⟨i,hi,hm,hmax⟩ := cg_protocol_measurable_probe_choice A hA
  have hC (j : Fin r) : Measurable (fun ω => cgMatrixColumn (A (i ω) ω) j) :=
    (PiLp.continuous_toLp 2 (fun _:Fin d => ℝ)).measurable.comp
      (measurable_pi_lambda _ (fun a => hm a j))
  obtain ⟨j,v,hj,hv,H⟩ := cg_protocol_max_column_measurable hr (fun ω => A (i ω) ω) hC
  exact ⟨i,j,v,hi,hj,hv,hmax,H⟩

end CondGeoVerif
end CGSource75

-- CGHonestStage
section CGSource76

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

structure CGHonestStep {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    {d m r : ℕ} (P : Ω → Matrix (Fin d) (Fin m) ℝ)
    (A : I → Ω → Matrix (Fin d) (Fin r) ℝ) (t : ℝ) where
  stop : Ω → Bool
  probe : Ω → I
  col : Ω → Fin r
  dir : Ω → Vec d
  hstop : Measurable stop
  hprobe : Measurable probe
  hcol : Measurable col
  hdir : Measurable dir
  maxA : ∀ ω i, frob (A i ω) ≤ frob (A (probe ω) ω)
  stop_iff : ∀ ω, stop ω = true ↔ frob (A (probe ω) ω) ≤ t
  hnorm : ∀ ω, ‖dir ω‖ = 1
  horth : ∀ ω, matVec (P ω)ᵀ (dir ω) = 0
  captured : ∀ ω, stop ω = false →
    frob (A (probe ω) ω) ≤ Real.sqrt r*⟪dir ω,cgMatrixColumn (A (probe ω) ω) (col ω)⟫

theorem cg_protocol_honest_step_exists {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype I] [Nonempty I]
    {d m r : ℕ} (hmd : m < d) (hr : 0 < r)
    (P : Ω → Matrix (Fin d) (Fin m) ℝ) (hP : ∀ a b,Measurable (fun ω => P ω a b))
    (hs : ∀ ω,P ω ∈ stiefel d m)
    (A : I → Ω → Matrix (Fin d) (Fin r) ℝ) (hA : ∀ i a b,Measurable (fun ω => A i ω a b))
    (horth : ∀ i ω,(P ω)ᵀ*A i ω=0) (t : ℝ) (ht : 0 < t) :
    Nonempty (CGHonestStep P A t) := by
  classical
  obtain ⟨pick,hpick,hAB,hmax⟩ := cg_protocol_measurable_probe_choice A hA
  let G (ω : Ω) := A (pick ω) ω
  have hm (j : Fin r) : Measurable (fun ω => cgMatrixColumn (G ω) j) :=
    (PiLp.continuous_toLp 2 (fun _:Fin d => ℝ)).measurable.comp
      (measurable_pi_lambda _ (fun i => hAB i j))
  obtain ⟨col,v,hcol,hv,hvEq,vc⟩ := cg_protocol_max_column_measurable_exact hr G hm
  obtain ⟨z,hz,hz'⟩ := cg_protocol_measurable_frame_fill hmd P hP hs
  let good := {ω : Ω | t < frob (G ω)}
  have hg : MeasurableSet good :=
    measurableSet_lt measurable_const (cg_protocol_matrix_frob_measurable G hAB)
  let stop (ω : Ω) := if ω ∈ good then false else true
  let dir (ω : Ω) := if ω ∈ good then v ω else z ω
  have hstop : Measurable stop := Measurable.ite hg measurable_const measurable_const
  have hd : Measurable dir := Measurable.ite hg hv hz
  have E (ω : Ω) : stop ω = true ↔ frob (G ω) ≤ t := by
    by_cases h : ω ∈ good
    · have h' : t < frob (G ω) := h
      simp [stop,h,not_le_of_gt h']
    · have h' : frob (G ω) ≤ t := le_of_not_gt h
      simp [stop,h,h']
  have vOrth (ω : Ω) : matVec (P ω)ᵀ (v ω)=0 := by
    rw [hvEq]
    let c := cgMatrixColumn (G ω) (col ω)
    have H := congrArg (fun W : Matrix (Fin m) (Fin r) ℝ => cgMatrixColumn W (col ω))
      (horth (pick ω) ω)
    rw [cg_protocol_matrix_column_mul] at H
    have H0 : matVec (P ω)ᵀ c=0 := H
    change (P ω)ᵀ.toEuclideanLin (‖c‖⁻¹ • c) = 0
    rw [map_smul]
    change ‖c‖⁻¹ • matVec (P ω)ᵀ c=0
    rw [H0,smul_zero]
  have hdir (ω : Ω) : ‖dir ω‖=1 ∧ matVec (P ω)ᵀ (dir ω)=0 := by
    by_cases h : ω ∈ good
    · rw [show dir ω=v ω from if_pos h]
      exact ⟨(vc ω (ht.trans (show t < frob (G ω) from h))).1,vOrth ω⟩
    · rw [show dir ω=z ω from if_neg h]
      exact hz' ω
  refine ⟨⟨stop,pick,col,dir,hstop,hpick,hcol,hd,hmax,E,fun ω => (hdir ω).1,
    fun ω => (hdir ω).2,?_⟩⟩
  intro ω h
  have hp : ω ∈ good := by
    by_contra hn
    have he : stop ω=true := if_neg hn
    rw [he] at h
    contradiction
  change frob (G ω) ≤ Real.sqrt r*⟪dir ω,cgMatrixColumn (G ω) (col ω)⟫
  rw [show dir ω=v ω from if_pos hp]
  exact (vc ω (ht.trans (show t < frob (G ω) from hp))).2

noncomputable def cg_protocol_honest_step {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype I] [Nonempty I]
    {d m r : ℕ} (hmd : m < d) (hr : 0 < r)
    (P : Ω → Matrix (Fin d) (Fin m) ℝ) (hP : ∀ a b,Measurable (fun ω => P ω a b))
    (hs : ∀ ω,P ω ∈ stiefel d m)
    (A : I → Ω → Matrix (Fin d) (Fin r) ℝ) (hA : ∀ i a b,Measurable (fun ω => A i ω a b))
    (horth : ∀ i ω,(P ω)ᵀ*A i ω=0) (t : ℝ) (ht : 0 < t) : CGHonestStep P A t :=
  Classical.choice (cg_protocol_honest_step_exists hmd hr P hP hs A hA horth t ht)

theorem CGHonestStep.sound_stop {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    {d m r : ℕ} {P : Ω → Matrix (Fin d) (Fin m) ℝ}
    {A : I → Ω → Matrix (Fin d) (Fin r) ℝ} {t : ℝ} (S : CGHonestStep P A t)
    (ω : Ω) (hstop : S.stop ω=true) (W : I → Matrix (Fin d) (Fin r) ℝ) (ξ : ℝ)
    (hclose : ∀ i,frob (A i ω-W i) ≤ ξ) :
    ∀ i,frob (W i) ≤ t+ξ := by
  intro i
  exact (cg_protocol_frob_approx_le (A i ω) (W i)).trans
    (add_le_add ((S.maxA ω i).trans ((S.stop_iff ω).mp hstop)) (hclose i))

theorem CGHonestStep.sound_append {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    {d m r : ℕ} {P : Ω → Matrix (Fin d) (Fin m) ℝ}
    {A : I → Ω → Matrix (Fin d) (Fin r) ℝ} {t : ℝ} (S : CGHonestStep P A t)
    (ω : Ω) (hstop : S.stop ω=false) (W : I → Matrix (Fin d) (Fin r) ℝ) (ξ : ℝ)
    (hr : 0 < r) (hclose : frob (A (S.probe ω) ω-W (S.probe ω)) ≤ ξ) :
    t/Real.sqrt r-ξ < ⟪S.dir ω,cgMatrixColumn (W (S.probe ω)) (S.col ω)⟫ := by
  have hn := S.hnorm ω
  have H := cg_protocol_matrix_column_estimation (A (S.probe ω) ω) (W (S.probe ω))
    (S.col ω) (S.dir ω) hn.le
  have hm : t < frob (A (S.probe ω) ω) := by
    by_contra! h
    have he := (S.stop_iff ω).mpr h
    rw [he] at hstop
    contradiction
  have hp : 0 < Real.sqrt (r:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hr)
  have hc : frob (A (S.probe ω) ω)/Real.sqrt r ≤
      ⟪S.dir ω,cgMatrixColumn (A (S.probe ω) ω) (S.col ω)⟫ :=
    (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact S.captured ω hstop)
  have ht := div_lt_div_of_pos_right hm hp
  linarith only [H,hc,ht,hclose]

end CondGeoVerif
end CGSource76

-- CGHonestFitStep
section CGSource77

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

abbrev CGFitSample (d n : ℕ) := Fin n → Vec d × Bool

structure CGMeasFrame (Ω : Type*) [MeasurableSpace Ω] (d m : ℕ) where
  P : Ω → Matrix (Fin d) (Fin m) ℝ
  measurable_entry : ∀ i j, Measurable (fun ω => P ω i j)
  valid : ∀ ω,P ω ∈ stiefel d m

noncomputable def cgFitStat {Ω I : Type*} {d m k r n : ℕ}
    (P : Ω → Matrix (Fin d) (Fin m) ℝ) (f : Vec k → Bool)
    (γ : I → Vec m → Vec r) (j : I) (w : Ω × CGFitSample d n) :
    Matrix (Fin d) (Fin r) ℝ :=
  (1/(n:ℝ)) • ∑ i,matObs f (P w.1) (γ j) (w.2 i)

theorem cg_protocol_fit_stat_entry_measurable {Ω I : Type*} [MeasurableSpace Ω]
    {d m k r n : ℕ} (F : CGMeasFrame Ω d m) (f : Vec k → Bool) (hf : Measurable f)
    (γ : I → Vec m → Vec r) (hγ : ∀ j,Measurable (γ j))
    (j : I) (a : Fin d) (b : Fin r) :
    Measurable (fun w : Ω × CGFitSample d n => cgFitStat F.P f γ j w a b) := by
  have H (i : Fin n) : Measurable (fun w : Ω × CGFitSample d n =>
      matObs f (F.P w.1) (γ j) (w.2 i) a b) :=
    cg_protocol_param_matObs (fun w : Ω × CGFitSample d n => F.P w.1) (fun w => w.2 i)
      (fun a b => (F.measurable_entry a b).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd) f hf (γ j) (hγ j) a b
  simp only [cgFitStat,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  exact (Finset.measurable_sum _ fun i _ => H i).const_mul _

theorem CGMeasFrame.fst_entry {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {d m : ℕ}
    (F : CGMeasFrame Ω d m) (a : Fin d) (b : Fin m) :
    Measurable (fun w : Ω × X => F.P w.1 a b) := by
  exact (F.measurable_entry a b).comp (measurable_fst : Measurable (Prod.fst : Ω × X → Ω))

noncomputable def cg_protocol_fit_step {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype I] [Nonempty I] {d m k r n : ℕ}
    (hmd : m < d) (hr : 0 < r)
    (F : CGMeasFrame Ω d m) (f : Vec k → Bool) (hf : Measurable f)
    (γ : I → Vec m → Vec r) (hγ : ∀ j,Measurable (γ j)) (t : ℝ) (ht : 0 < t) :
    CGHonestStep (fun w : Ω × CGFitSample d n => F.P w.1) (cgFitStat F.P f γ) t :=
  cg_protocol_honest_step hmd hr (fun w => F.P w.1)
    (F.fst_entry (X:=CGFitSample d n))
    (fun w => F.valid w.1) (cgFitStat F.P f γ)
    (cg_protocol_fit_stat_entry_measurable F f hf γ hγ)
    (fun i w => cg_protocol_matrix_empirical_orthogonal (F.P w.1) (F.valid w.1)
      f (γ i) w.2) t ht

noncomputable def CGHonestStep.append {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    {d m r : ℕ} {P : Ω → Matrix (Fin d) (Fin m) ℝ}
    {A : I → Ω → Matrix (Fin d) (Fin r) ℝ} {t : ℝ} (S : CGHonestStep P A t)
    (hP : ∀ i j,Measurable (fun ω => P ω i j)) (h : ∀ ω,P ω ∈ stiefel d m) :
    CGMeasFrame Ω d (m+1) :=
  ⟨fun ω => cgAppendCol (P ω) (S.dir ω),
    cg_protocol_matrix_append_measurable P S.dir hP S.hdir,
    fun ω => cg_protocol_matrix_append_stiefel _ (h ω) _ (S.hnorm ω) (S.horth ω)⟩

noncomputable def cg_protocol_fit_step_frame {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype I] [Nonempty I] {d m k r n : ℕ}
    (hmd : m < d) (hr : 0 < r)
    (F : CGMeasFrame Ω d m) (f : Vec k → Bool) (hf : Measurable f)
    (γ : I → Vec m → Vec r) (hγ : ∀ j,Measurable (γ j)) (t : ℝ) (ht : 0 < t) :
    CGMeasFrame (Ω × CGFitSample d n) d (m+1) :=
  (cg_protocol_fit_step hmd hr F f hf γ hγ t ht).append
    (F.fst_entry (X:=CGFitSample d n)) (fun w => F.valid w.1)

end CondGeoVerif
end CGSource77

-- CGExponentialBudget
section CGSource78

/-- Turning a finite-cover exponential failure bound into a sample budget
linear in dimension and logarithmic in confidence. -/
theorem cg_exponential_budget (T C t : ℝ) (hT : 1 ≤ T) (hC : 1 ≤ C) (ht : 0 < t)
    (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1/4 →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ B * (d + Real.log (1/δ)) ∧
        T * C^(d*k) * (2 * Real.exp (-(2 * (n : ℝ) * t^2))) ≤ δ := by
  let a := Real.log (2*T)
  let b := (k : ℝ) * Real.log C
  let q := 2*t^2
  let L := Real.log 4
  have ha : 0 ≤ a := Real.log_nonneg (by linarith)
  have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hC)
  have hq : 0 < q := by dsimp [q]; positivity
  have hL : 0 < L := Real.log_pos (by norm_num)
  let B : ℝ := ((a + 1 + q)/L + b + 1)/q
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro d δ hδ hδ'
  let z := Real.log (1/δ)
  have HZ : L ≤ z := Real.log_le_log (by norm_num) (by
    apply (le_div_iff₀ hδ).mpr
    linarith)
  have hz : 0 < z := hL.trans_le HZ
  let v : ℝ := (a + b * d + z + 1)/q
  let n := ⌈v⌉₊
  have hv : 0 < v := by
    apply div_pos _ hq
    have := mul_nonneg hb (Nat.cast_nonneg d)
    linarith
  have hvn : v ≤ (n : ℝ) := Nat.le_ceil v
  have hn : 0 < n := by exact_mod_cast hv.trans_le hvn
  have hnv : (n : ℝ) ≤ v+1 := (Nat.ceil_lt_add_one hv.le).le
  refine ⟨n,hn,?_,?_⟩
  · have hh : a+1+q ≤ ((a+1+q)/L)*z := by
      calc
        _ = ((a+1+q)/L)*L := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left HZ (by positivity)
    have hdz : 0 ≤ (d : ℝ) + z := by positivity
    have H := (mul_le_mul_of_nonneg_right hnv hq.le)
    have He : (v+1)*q = a + b*d + z + 1 + q := by dsimp [v]; field_simp <;> ring
    rw [He] at H
    have H' : (n : ℝ)*q ≤ ((a+1+q)/L + b + 1)*((d : ℝ)+z) := by
      have h₁ := mul_nonneg (show 0 ≤ (a+1+q)/L by positivity) (Nat.cast_nonneg (α := ℝ) d)
      have h₂ := mul_nonneg hb hz.le
      nlinarith only [H, hh, h₁, h₂, (Nat.cast_nonneg (α := ℝ) d)]
    rw [show B * ((d : ℝ) + z) = ((a+1+q)/L + b + 1)*((d : ℝ)+z)/q by
      dsimp [B]; ring]
    exact (le_div_iff₀ hq).mpr H'
  · have HN : a + b * d + z + 1 ≤ (n : ℝ)*q := (div_le_iff₀ hq).mp hvn
    have hE : Real.exp (a + b * d) = 2*T*C^(d*k) := by
      rw [Real.exp_add]
      have h1 : Real.exp a = 2*T := Real.exp_log (by linarith)
      rw [h1]
      congr 1
      rw [← Real.exp_log (show 0 < C by linarith), ← Real.exp_nat_mul]
      congr 1
      dsimp [b]
      push_cast
      ring
    have hδeq : Real.exp (-z) = δ := by
      rw [Real.exp_neg, show Real.exp z = 1/δ from Real.exp_log (by positivity)]
      simp
    calc
      _ = Real.exp (a + b*d - (n : ℝ)*q) := by
        rw [Real.exp_sub, hE, div_eq_mul_inv, ← Real.exp_neg]
        dsimp [q]
        ring
      _ ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := hδeq
end CGSource78

-- CGMatrixFitBudget
section CGSource79

namespace CondGeoVerif

theorem cg_protocol_matrix_fit_budget (K : ℕ) {B ξ T : ℝ} (hB : 0 < B) (hξ : 0 < ξ) (hT : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1/4 →
      ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ C*(d+Real.log (1/δ)) ∧
        ∀ r ≤ K, T*(2 * 5^(d*r)*Real.exp (-((n:ℝ)*ξ^2)/(64*B^2))) ≤ δ := by
  let t := ξ/(Real.sqrt 128*B)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨C,hC,H⟩ := cg_exponential_budget T 5 t hT (by norm_num) ht K
  refine ⟨C,hC,fun d δ hδ hδ' => ?_⟩
  obtain ⟨n,hn,hs,Hn⟩ := H d δ hδ hδ'
  refine ⟨n,hn,hs,fun r hr => ?_⟩
  have E : -((n:ℝ)*ξ^2)/(64*B^2) = -(2*(n:ℝ)*t^2) := by
    unfold t
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 128)]
    field_simp [hB.ne']
    <;> ring
  rw [E]
  have hk : (5:ℝ)^(d*r) ≤ 5^(d*K) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d hr)
  calc
    _ ≤ T*(2 * 5^(d*K)*Real.exp (-(2*(n:ℝ)*t^2))) := by gcongr
    _ = T * 5^(d*K) * (2 * Real.exp (-(2*(n:ℝ)*t^2))) := by ring
    _ ≤ δ := Hn

end CondGeoVerif
end CGSource79

-- CGFiniteFit
section CGSource80

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix
namespace CondGeoVerif

theorem cg_protocol_matrix_fit_finite {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {d m k r : ℕ}
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hkm : k ≤ m) (hmd : m ≤ d) {B : ℝ} (hB : 0 < B)
    (P : Ω → Matrix (Fin d) (Fin m) ℝ)
    (hP : ∀ i j,Measurable (fun ω => P ω i j)) (hs : ∀ ω,P ω ∈ stiefel d m)
    (f : Vec k → Bool) (hf : Measurable f) (γ : I → Vec m → Vec r)
    (hγ : ∀ i, Measurable (γ i)) (hγB : ∀ i u,‖γ i u‖ ≤ B)
    (μ : ProbabilityMeasure (Vec d × Bool))
    (hμ : GaussMarginal (μ : Measure (Vec d × Bool))) (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    (ν.prod (sampleLaw μ n)) {w : Ω × (Fin n → Vec d × Bool) |
      ∃ j, ξ < frob ((1/(n:ℝ)) • (∑ i,matObs f (P w.1) (γ j) (w.2 i)) -
        vecStat (μ : Measure (Vec d × Bool)) f (P w.1) (γ j))} ≤
      ENNReal.ofReal ((Fintype.card I:ℝ) * (2 * 5 ^ (d * r) *
        Real.exp (-((n:ℝ)*ξ^2)/(64*B^2)))) := by
  let A (j : I) := {w : Ω × (Fin n → Vec d × Bool) |
      ξ < frob ((1/(n:ℝ)) • (∑ i,matObs f (P w.1) (γ j) (w.2 i)) -
        vecStat (μ : Measure (Vec d × Bool)) f (P w.1) (γ j))}
  let L := 2 * 5 ^ (d * r) * Real.exp (-((n:ℝ)*ξ^2)/(64*B^2))
  have H (j : I) : (ν.prod (sampleLaw μ n)) (A j) ≤ ENNReal.ofReal L :=
    cg_protocol_matrix_fit_fresh ν hkm hmd hB P hP hs f hf (γ j) (hγ j) (hγB j) μ hμ n ξ hξ
  have E : {w | ∃ j, w ∈ A j} = ⋃ j, A j := by ext w; simp
  change (ν.prod (sampleLaw μ n)) {w | ∃ j,w ∈ A j} ≤ _
  rw [E]
  calc
    _ ≤ ∑ j : I, (ν.prod (sampleLaw μ n)) (A j) := measure_iUnion_fintype_le (ν.prod (sampleLaw μ n)) A
    _ ≤ ∑ _j : I, ENNReal.ofReal L := Finset.sum_le_sum (fun j _ => H j)
    _ = _ := by
      change ∑ _ : I, ENNReal.ofReal L = ENNReal.ofReal ((Fintype.card I:ℝ) * L)
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]

end CondGeoVerif
end CGSource80

-- CGHonestFitPath
section CGSource81

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

section

variable {Ω : Type} [MeasurableSpace Ω] {d k T n : ℕ}
variable (I : ℕ → Type) [∀ j,MeasurableSpace (I j)] [∀ j,MeasurableSingletonClass (I j)]
  [∀ j,Fintype (I j)] [∀ j,Nonempty (I j)]

abbrev cgFitHistory (Ω : Type) (d n t : ℕ) := cgHistory Ω (CGFitSample d n) t
abbrev cgFitRank (k d t : ℕ) := min k (d-(k+t))

variable (G : (j : ℕ) → I j → Vec (k+j) → Vec (cgFitRank k d j))
  (hG : ∀ j i, Measurable (G j i))
variable (F : CGMeasFrame Ω d k) (f : Vec k → Bool) (hf : Measurable f)
  (z : ℝ) (hz : 0 < z)
variable (hk : 1 ≤ k) (hT : k+T ≤ d)

theorem cg_protocol_fit_rank_pos {k d T j : ℕ} (hk : 1 ≤ k) (hT : k+T ≤ d) (hj : j < T) :
    0 < cgFitRank k d j := by
  unfold cgFitRank
  omega

noncomputable def cgHonestFitPath :
    (j : ℕ) → j ≤ T → CGMeasFrame (cgFitHistory Ω d n j) d (k+j)
  | 0, _ => F
  | j+1, hj =>
    cg_protocol_fit_step_frame (by omega : k+j < d)
      (cg_protocol_fit_rank_pos hk hT (by omega))
      (cgHonestFitPath j (by omega)) f hf (G j) (hG j) z hz

noncomputable def cgHonestFitPathStep (j : ℕ) (hj : j < T) :
    CGHonestStep (fun w : cgFitHistory Ω d n (j+1) =>
        (cgHonestFitPath I G hG F f hf z hz hk hT j hj.le).P w.1)
      (cgFitStat (cgHonestFitPath I G hG F f hf z hz hk hT j hj.le).P f (G j)) z :=
  cg_protocol_fit_step (by omega : k+j < d) (cg_protocol_fit_rank_pos hk hT hj)
    (cgHonestFitPath I G hG F f hf z hz hk hT j hj.le) f hf (G j) (hG j) z hz

theorem cg_protocol_honest_fit_path_succ (j : ℕ) (hj : j < T)
    (w : cgFitHistory Ω d n (j+1)) :
    (cgHonestFitPath I G hG F f hf z hz hk hT (j+1) (by omega)).P w =
      cgAppendCol ((cgHonestFitPath I G hG F f hf z hz hk hT j hj.le).P w.1)
        ((cgHonestFitPathStep I G hG F f hf z hz hk hT j hj).dir w) := rfl

theorem cg_protocol_honest_fit_path_prefix (a b : ℕ) (ha : a ≤ b) (hb : b ≤ T)
    (w : cgFitHistory Ω d n b) (l : Fin d) (u : Fin (k+a)) :
    (cgHonestFitPath I G hG F f hf z hz hk hT b hb).P w l
      (Fin.castLE (Nat.add_le_add_left ha k) u) =
    (cgHonestFitPath I G hG F f hf z hz hk hT a (ha.trans hb)).P
      (cgHistoryPrefix ha w) l u := by
  induction b with
  | zero =>
    have H : a=0 := by omega
    subst a
    rw [cg_protocol_history_prefix_last]
    rfl
  | succ b ih =>
    by_cases h : a≤ b
    · have hbt : b< T := by omega
      have E : Fin.castLE (Nat.add_le_add_left ha k) u =
          (Fin.castLE (Nat.add_le_add_left h k) u).castSucc := rfl
      rw [cg_protocol_honest_fit_path_succ I G hG F f hf z hz hk hT b hbt,
        E,cg_protocol_append_col_old,cg_protocol_history_prefix_succ h]
      exact ih h hbt.le w.1
    · have H : a=b+1 := by omega
      subst a
      rw [cg_protocol_history_prefix_last]
      rfl

end

end CondGeoVerif
end CGSource81

-- CGHonestAugmentationCap
section CGSource82

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

structure CGHistoricalAugment {d M k k₀ : ℕ} (i : Fin M)
    (Q : Matrix (Fin d) (Fin M) ℝ) (P₀ : Matrix (Fin d) (Fin k₀) ℝ)
    (μ : Measure (Vec d × Bool)) (f : Vec k → Bool) (B τ : ℝ) where
  rank : ℕ
  old : Matrix (Fin d) (Fin i.val) ℝ
  v : Vec d
  γ : Vec i.val → Vec rank
  j : Fin rank
  copyCols : ∀ a b, Q a (cgPrefixAt i b).val = old a b
  col : ∀ a,Q a i = v a
  orthogonal : matVec oldᵀ v = 0
  anchor : old*coordFrame i.val k = P₀*coordFrame k₀ k
  hγ : Measurable γ
  bound : ∀ u,‖γ u‖ ≤ B
  signal : τ ≤ ⟪v,cgMatrixColumn (vecStat μ f old γ) j⟫

set_option maxHeartbeats 850000 in
theorem cg_protocol_actual_augmentation_cap {d M k k₀ : ℕ}
    (Q : Matrix (Fin d) (Fin M) ℝ) (hQ : Q ∈ stiefel d M)
    (P₀ : Matrix (Fin d) (Fin k₀) ℝ)
    (μ : Measure (Vec d × Bool)) [IsProbabilityMeasure μ] (hμ : GaussMarginal μ)
    (f : Vec k → Bool) (hf : Measurable f) (B τ : ℝ) (hB : 0 < B) (hτ : 0 < τ)
    (S : Finset (Fin M))
    (stage : ∀ i ∈ S, Nonempty (CGHistoricalAugment i Q P₀ μ f B τ)) :
    (S.card:ℝ)*τ^2 ≤ B^2 := by
  classical
  let st (i : Fin M) (hi : i ∈ S) := Classical.choice (stage i hi)
  let β (i : Fin M) (a : cgRevealPrefix i → ℝ) :=
    if hi : i ∈ S then cgHistoricalProbeWeight i (st i hi).γ (st i hi).j a else 0
  let e (p : Vec d × Bool) := errInd f P₀ p
  have he : Measurable e := by
    let h := frameRule f (P₀ * coordFrame k₀ k)
    have hme : Measurable h := hf.comp (cg_matVec_continuous (P₀*coordFrame k₀ k)ᵀ).measurable
    have H : MeasurableSet {p : Vec d × Bool | h p.1 ≠ p.2} :=
      (measurableSet_eq_fun (hme.comp measurable_fst) measurable_snd).compl
    have hh : Measurable (fun p : Vec d × Bool => decide (h p.1 ≠ p.2)) := by
      apply measurable_to_bool
      convert H using 1
      ext p
      change decide (h p.1 ≠ p.2) = true ↔ h p.1 ≠ p.2
      simp only [decide_eq_true_eq]
    have eq (p : Vec d × Bool) : e p = ind (decide (h p.1 ≠ p.2)) :=
      cg_protocol_err_as_base f P₀ p
    rw [show e = (fun p => ind (decide (h p.1 ≠ p.2))) from funext eq]
    exact cg_ind_measurable.comp hh
  have heb (p : Vec d × Bool) : |e p| ≤ 1 := by
    have H : 0 ≤ e p ∧ e p ≤ 1 := cg_ind_bounds _
    rw [abs_of_nonneg H.1]
    exact H.2
  have hβ (i : Fin M) : Measurable (β i) := by
    by_cases h : i ∈ S
    · simpa only [β,dif_pos h] using
        cg_protocol_historical_weight_measurable i (st i h).γ (st i h).hγ (st i h).j
    · simp [β,h,measurable_const]
  have hb (i : Fin M) (u : cgRevealPrefix i → ℝ) : |β i u| ≤ B := by
    by_cases hi : i ∈ S
    · simp only [β,dif_pos hi]
      let q := WithLp.toLp 2 (fun a => u (cgPrefixAt i a))
      change |(st i hi).γ q (st i hi).j| ≤ B
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ _).trans ((st i hi).bound q)
    · simpa [β,hi] using hB.le
  apply cg_protocol_gaussian_frame_selected_budget μ hμ Q hQ β hβ B τ hB hτ hb e he heb S
  intro i hi
  let v := st i hi
  have E := cg_protocol_historical_matrix_signal μ hμ i Q v.old v.v v.copyCols v.col
    v.orthogonal f hf v.γ v.hγ B v.bound v.j
  have hE (p : Vec d × Bool) : errInd f v.old p = e p :=
    cg_protocol_anchor_error_stable v.old P₀ f v.anchor p
  simp_rw [hE] at E
  have H := v.signal
  rw [E] at H
  simpa only [cgRevealScore,β,dif_pos hi,v] using H

end CondGeoVerif
end CGSource82

-- CGHonestFitPathCap
section CGSource83

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

section

variable {Ω : Type} [MeasurableSpace Ω] {d k T n : ℕ}
variable (I : ℕ → Type) [∀ j,MeasurableSpace (I j)] [∀ j,MeasurableSingletonClass (I j)]
  [∀ j,Fintype (I j)] [∀ j,Nonempty (I j)]
variable (G : (j : ℕ) → I j → Vec (k+j) → Vec (cgFitRank k d j))
  (hG : ∀ j i, Measurable (G j i))
variable (F : CGMeasFrame Ω d k) (f : Vec k → Bool) (hf : Measurable f)
  (z : ℝ) (hz : 0 < z)
variable (hk : 1 ≤ k) (hT : k+T ≤ d)

noncomputable abbrev cgFramePathAt (w : cgFitHistory Ω d n T) (j : ℕ) (hj : j≤ T) :
    Matrix (Fin d) (Fin (k+j)) ℝ :=
  (cgHonestFitPath I G hG F f hf z hz hk hT j hj).P (cgHistoryPrefix hj w)

noncomputable abbrev cgFitPathStop (w : cgFitHistory Ω d n T) (j : ℕ) (hj : j< T) : Bool :=
  (cgHonestFitPathStep I G hG F f hf z hz hk hT j hj).stop
    (cgHistoryPrefix (by omega : j+1≤ T) w)

theorem cg_protocol_fit_path_anchor (w : cgFitHistory Ω d n T) (j : ℕ) (hj : j≤ T) :
    cgFramePathAt I G hG F f hf z hz hk hT w j hj * coordFrame (k+j) k =
      F.P (cgHistoryPrefix (Nat.zero_le T) w) * coordFrame k k := by
  let v := cgHistoryPrefix hj w
  have E : cgHistoryPrefix (Nat.zero_le j) v = cgHistoryPrefix (Nat.zero_le T) w :=
    cg_protocol_history_prefix_trans (Nat.zero_le j) hj w
  ext l u
  rw [cg_protocol_anchor_frame_apply (Nat.le_add_right k j),cg_protocol_anchor_frame_apply (le_refl k)]
  unfold cgFramePathAt
  have H := cg_protocol_honest_fit_path_prefix I G hG F f hf z hz hk hT
    0 j (Nat.zero_le j) hj v l u
  rw [E] at H
  exact H

theorem cg_protocol_fit_path_current {j : ℕ} (hj : j< T) (w : cgFitHistory Ω d n T) :
    (cgHistoryPrefix (by omega : j+1≤ T) w).1 = cgHistoryPrefix (by omega : j≤ T) w := by
  let x := cgHistoryPrefix (by omega : j+1≤ T) w
  have H := cg_protocol_history_prefix_succ (le_refl j) x
  rw [cg_protocol_history_prefix_last] at H
  exact H.symm.trans (cg_protocol_history_prefix_trans (Nat.le_succ j) (by omega) w)

set_option maxHeartbeats 1550000 in
theorem cg_protocol_fit_path_no_stop_count
    (μ : Measure (Vec d × Bool)) [IsProbabilityMeasure μ] (hμ : GaussMarginal μ)
    (B ξ : ℝ) (hB : 0 < B) (hξ : 0 < ξ)
    (hγB : ∀ j i u, ‖G j i u‖ ≤ B)
    (hrate : ∀ j< T, ξ ≤ z/Real.sqrt (cgFitRank k d j) - ξ)
    (w : cgFitHistory Ω d n T)
    (nostop : ∀ j, ∀ hj : j< T, cgFitPathStop I G hG F f hf z hz hk hT w j hj=false)
    (good : ∀ (j : ℕ) (hj : j< T) (i : I j),
      let P := cgFramePathAt I G hG F f hf z hz hk hT w j hj.le
      let x := cgHistoryPrefix (by omega : j+1≤ T) w
      frob ((1/(n:ℝ)) • (∑ a,matObs f P (G j i) (x.2 a)) -
        vecStat μ f P (G j i)) ≤ ξ) :
    (T:ℝ)*ξ^2 ≤ B^2 := by
  classical
  let Q := cgFramePathAt I G hG F f hf z hz hk hT w T le_rfl
  have hQ : Q ∈ stiefel d (k+T) :=
    (cgHonestFitPath I G hG F f hf z hz hk hT T le_rfl).valid _
  let P₀ := F.P (cgHistoryPrefix (Nat.zero_le T) w)
  let emb : Fin T ↪ Fin (k+T) := ⟨Fin.natAdd k,fun _ _ h => by
    apply Fin.ext
    have H := congrArg Fin.val h
    simpa using H⟩
  let S := (Finset.univ : Finset (Fin T)).map emb
  have st (i : Fin (k+T)) (hi : i∈S) :
      Nonempty (CGHistoricalAugment i Q P₀ μ f B ξ) := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    let x := cgHistoryPrefix (by omega : j.val+1≤ T) w
    let J := cgHonestFitPathStep (n:=n) I G hG F f hf z hz hk hT j.val j.isLt
    let P := cgFramePathAt I G hG F f hf z hz hk hT w j.val j.isLt.le
    let v := J.dir x
    let g := G j.val (J.probe x)
    let col := J.col x
    have hx : x.1 = cgHistoryPrefix (by omega : j.val≤ T) w :=
      cg_protocol_fit_path_current (k:=k) j.isLt w
    have horm : matVec Pᵀ v=0 := by
      have H := J.horth x
      change matVec ((cgHonestFitPath I G hG F f hf z hz hk hT j.val j.isLt.le).P x.1)ᵀ v=0 at H
      rw [hx] at H
      exact H
    have Hcap := J.sound_append x (nostop j.val j.isLt) (fun i =>
      vecStat μ f ((cgHonestFitPath I G hG F f hf z hz hk hT j.val j.isLt.le).P x.1) (G j.val i))
      ξ (cg_protocol_fit_rank_pos hk hT j.isLt) (by
        unfold cgFitStat
        rw [hx]
        exact good j.val j.isLt (J.probe x))
    change z/Real.sqrt (cgFitRank k d j.val)-ξ < ⟪v,cgMatrixColumn
      (vecStat μ f ((cgHonestFitPath I G hG F f hf z hz hk hT j.val j.isLt.le).P x.1) g) col⟫ at Hcap
    rw [hx] at Hcap
    refine ⟨⟨cgFitRank k d j.val,P,v,g,col,?_,?_,horm,?_,hG _ _,hγB _ _,
      (hrate _ j.isLt).trans Hcap.le⟩⟩
    · intro a b
      have H := cg_protocol_honest_fit_path_prefix I G hG F f hf z hz hk hT
        j.val T j.isLt.le le_rfl w a b
      unfold Q cgFramePathAt
      rw [cg_protocol_history_prefix_last]
      exact H
    · intro a
      have H := cg_protocol_honest_fit_path_prefix I G hG F f hf z hz hk hT
        (j.val+1) T (by omega) le_rfl w a (Fin.last (k+j.val))
      unfold Q cgFramePathAt
      rw [cg_protocol_history_prefix_last]
      rw [show (cgHonestFitPath (n:=n) I G hG F f hf z hz hk hT T le_rfl).P w a (emb j) = _ from H]
      rw [cg_protocol_honest_fit_path_succ I G hG F f hf z hz hk hT j.val j.isLt,
        cg_protocol_append_col_last]
    · exact cg_protocol_fit_path_anchor I G hG F f hf z hz hk hT w j.val j.isLt.le
  have H := cg_protocol_actual_augmentation_cap Q hQ P₀ μ hμ f hf B ξ hB hξ S st
  simpa [S] using H

end

end CondGeoVerif
end CGSource83

-- CGHonestFitProbability
section CGSource84

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

theorem cg_protocol_matrix_fit_fixed_finite {I : Type*} [Fintype I] {d m k r : ℕ}
    (hkm : k≤ m) (hmd : m≤ d) {B : ℝ} (hB : 0 < B)
    (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m)
    (f : Vec k → Bool) (hf : Measurable f) (γ : I → Vec m → Vec r)
    (hγ : ∀ i, Measurable (γ i)) (hγB : ∀ i u,‖γ i u‖ ≤ B)
    (μ : ProbabilityMeasure (Vec d × Bool))
    (hμ : GaussMarginal (μ : Measure (Vec d × Bool))) (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    (sampleLaw μ n) {w : CGFitSample d n |
      ∃ j, ξ < frob ((1/(n:ℝ)) • (∑ i,matObs f P (γ j) (w i)) -
        vecStat (μ : Measure (Vec d × Bool)) f P (γ j))} ≤
      ENNReal.ofReal ((Fintype.card I:ℝ) * (2 * 5 ^ (d * r) *
        Real.exp (-((n:ℝ)*ξ^2)/(64*B^2)))) := by
  let A (j : I) := {w : CGFitSample d n |
      ξ < frob ((1/(n:ℝ)) • (∑ i,matObs f P (γ j) (w i)) -
        vecStat (μ : Measure (Vec d × Bool)) f P (γ j))}
  let L := 2 * 5 ^ (d * r) * Real.exp (-((n:ℝ)*ξ^2)/(64*B^2))
  have H (j : I) : sampleLaw μ n (A j) ≤ ENNReal.ofReal L :=
    cg_protocol_matrix_tail hkm hmd hB f hf P hP (γ j) (hγ j) (hγB j) μ hμ n ξ hξ
  have E : {w | ∃ j, w ∈ A j} = ⋃ j, A j := by ext w; simp
  change sampleLaw μ n {w | ∃ j,w ∈ A j} ≤ _
  rw [E]
  calc
    _ ≤ ∑ j : I,sampleLaw μ n (A j) := measure_iUnion_fintype_le (sampleLaw μ n) A
    _ ≤ ∑ _j : I,ENNReal.ofReal L := Finset.sum_le_sum (fun j _ => H j)
    _ = _ := by
      change ∑ _ : I, ENNReal.ofReal L = ENNReal.ofReal ((Fintype.card I:ℝ) * L)
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]

section

variable {Ω : Type} [MeasurableSpace Ω] {d k T n : ℕ}
variable (I : ℕ → Type) [∀ j,MeasurableSpace (I j)] [∀ j,MeasurableSingletonClass (I j)]
  [∀ j,Fintype (I j)] [∀ j,Nonempty (I j)]
variable (G : (j : ℕ) → I j → Vec (k+j) → Vec (cgFitRank k d j))
  (hG : ∀ j i, Measurable (G j i))
variable (F : CGMeasFrame Ω d k) (f : Vec k → Bool) (hf : Measurable f)
  (z : ℝ) (hz : 0 < z)
variable (hk : 1 ≤ k) (hT : k+T≤ d)

set_option maxHeartbeats 1400000 in
theorem cg_protocol_honest_fit_path_probability
    (M : Measure Ω) [IsProbabilityMeasure M]
    (μ : ProbabilityMeasure (Vec d × Bool)) (hμ : GaussMarginal (μ : Measure (Vec d × Bool)))
    (Bad₀ : Set Ω) (hBad₀ : MeasurableSet Bad₀) (α β : ℝ≥0∞) (ha : M Bad₀ ≤ α)
    (B ξ : ℝ) (hB : 0 < B) (hξ : 0 < ξ) (hγ : ∀ j i u,‖G j i u‖ ≤ B)
    (hbound : ∀ j< T, ENNReal.ofReal ((Fintype.card (I j):ℝ) * (2 * 5 ^ (d * cgFitRank k d j) *
      Real.exp (-((n:ℝ)*ξ^2)/(64*B^2)))) ≤ β) :
    ∃ Good : Set (cgFitHistory Ω d n T), MeasurableSet Good ∧
      cgHistoryLaw M (sampleLaw μ n) T Goodᶜ ≤ α+(T:ℝ≥0∞)*β ∧
      ∀ w∈Good, cgHistoryPrefix (Nat.zero_le T) w ∉ Bad₀ ∧
        ∀ (j : ℕ) (hj : j< T) (i : I j),
          let P := cgFramePathAt I G hG F f hf z hz hk hT w j hj.le
          let x := cgHistoryPrefix (by omega : j+1≤ T) w
          frob ((1/(n:ℝ)) • (∑ a,matObs f P (G j i) (x.2 a)) -
            vecStat (μ : Measure (Vec d × Bool)) f P (G j i)) ≤ ξ := by
  classical
  let Bad (j : ℕ) : Set (cgFitHistory Ω d n j × CGFitSample d n) :=
    if hj : j< T then
      {w | ∃ i : I j,
        let P := (cgHonestFitPath (n:=n) I G hG F f hf z hz hk hT j hj.le).P w.1
        ξ < frob ((1/(n:ℝ)) • (∑ a,matObs f P (G j i) (w.2 a)) -
          vecStat (μ : Measure (Vec d × Bool)) f P (G j i))}
    else ∅
  have hBad (j : ℕ) : MeasurableSet (Bad j) := by
    by_cases hj : j< T
    · simp only [Bad,dif_pos hj]
      let P := (cgHonestFitPath (n:=n) I G hG F f hf z hz hk hT j hj.le).P
      let S (i : I j) := {w : cgFitHistory Ω d n j × CGFitSample d n |
        ξ < frob ((1/(n:ℝ)) • (∑ a,matObs f (P w.1) (G j i) (w.2 a)) -
          vecStat (μ : Measure (Vec d × Bool)) f (P w.1) (G j i))}
      have E : {w | ∃ i, w∈S i} = ⋃ i,S i := by ext w; simp
      change MeasurableSet {w | ∃ i,w∈S i}
      rw [E]
      exact MeasurableSet.iUnion (fun i =>
        cg_protocol_matrix_fit_joint_bad P
          (cgHonestFitPath (n:=n) I G hG F f hf z hz hk hT j hj.le).measurable_entry
          f hf (G j i) (hG j i) μ ξ)
    · simp [Bad,hj]
  have hsec (j : ℕ) (u : cgFitHistory Ω d n j) : sampleLaw μ n (Prod.mk u ⁻¹' Bad j) ≤ β := by
    by_cases hj : j< T
    · simp only [Bad,dif_pos hj]
      let P := (cgHonestFitPath (n:=n) I G hG F f hf z hz hk hT j hj.le).P u
      have HP := (cgHonestFitPath (n:=n) I G hG F f hf z hz hk hT j hj.le).valid u
      have H := cg_protocol_matrix_fit_fixed_finite (Nat.le_add_right k j)
        (by omega : k+j≤ d) hB P HP f hf (G j) (hG j) (hγ j) μ hμ n ξ hξ
      exact H.trans (hbound j hj)
    · simp [Bad,hj]
  have hπ : IsProbabilityMeasure (sampleLaw μ n) := by unfold sampleLaw; infer_instance
  let Good := (cgHistoryBad Bad₀ Bad T)ᶜ
  refine ⟨Good,(cg_protocol_history_bad_measurable Bad₀ hBad₀ Bad hBad T).compl,?_,?_⟩
  · simpa only [Good,compl_compl] using
      cg_protocol_history_bad_measure M (sampleLaw μ n) Bad₀ Bad hBad α β ha hsec T
  · intro w hw
    have H := cg_protocol_history_good_prefix Bad₀ Bad (Nat.zero_le T) w hw
    refine ⟨H,fun j hj i => ?_⟩
    let x := cgHistoryPrefix (by omega : j+1≤ T) w
    have hx : x ∉ cgHistoryBad Bad₀ Bad (j+1) :=
      cg_protocol_history_good_prefix Bad₀ Bad (by omega) w hw
    have hnx : x ∉ Bad j := fun h => hx (Or.inr h)
    unfold Bad at hnx
    rw [dif_pos hj] at hnx
    by_contra! h
    apply hnx
    refine ⟨i,?_⟩
    rw [cg_protocol_fit_path_current (k:=k) hj w]
    exact lt_of_not_ge h

end

end CondGeoVerif
end CGSource84

-- CGMeasurableStopTime
section CGSource85

open Set MeasureTheory
namespace CondGeoVerif

theorem cg_protocol_measurable_finite_stop {Ω : Type*} [MeasurableSpace Ω] (T : ℕ)
    (stop : (j : ℕ) → j< T → Ω → Bool) (hs : ∀ j hj,Measurable (stop j hj)) :
    ∃ choose : Ω → Fin (T+1), Measurable choose ∧
      (∀ ω (h : (choose ω).val< T), stop (choose ω).val h ω=true) ∧
      (∀ ω j (hj : j< T), j < (choose ω).val → stop j hj ω=false) := by
  classical
  let A (ω : Ω) (j : ℕ) : Prop := if h : j< T then stop j h ω=true else j=T
  have ha (j : ℕ) : MeasurableSet {ω | A ω j} := by
    by_cases h : j< T
    · simp only [A,dif_pos h]
      change MeasurableSet (stop j h ⁻¹' ({true} : Set Bool))
      exact hs j h (measurableSet_singleton true)
    · simp [A,h]
  have hall (ω : Ω) : ∃ j,A ω j := ⟨T,by simp [A]⟩
  let c (ω : Ω) := Nat.find (hall ω)
  have hc : Measurable c := by
    apply measurable_to_countable'
    intro j
    have H : c ⁻¹' ({j} : Set ℕ) = {ω | A ω j} ∩ ⋂ i : Fin j, {ω | ¬ A ω i.val} := by
      ext w
      change c w=j ↔ w∈_
      rw [Set.mem_inter_iff,Set.mem_iInter]
      change c w=j ↔ A w j ∧ ∀ i : Fin j, ¬ A w i.val
      rw [show c w=Nat.find (hall w) from rfl,Nat.find_eq_iff]
      exact and_congr_right (fun _ => ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩)
    rw [H]
    exact (ha j).inter (MeasurableSet.iInter (fun i => (ha i.val).compl))
  have hcb (ω : Ω) : c ω< T+1 := by
    have H : c ω≤ T := Nat.find_min' (hall ω) (by simp [A])
    omega
  let Z (ω : Ω) : Fin (T+1) := ⟨c ω,hcb ω⟩
  refine ⟨Z,?_,?_,?_⟩
  · apply measurable_to_countable'
    intro j
    have E : Z ⁻¹' ({j} : Set (Fin (T+1))) = c ⁻¹' {j.val} := by
      ext w
      change Z w=j ↔ c w=j.val
      exact Fin.ext_iff
    rw [E]
    exact hc (measurableSet_singleton _)
  · intro ω h
    have H := Nat.find_spec (hall ω)
    simpa only [A,dif_pos h,Z,c] using H
  · intro ω j hj h
    have H := Nat.find_min (hall ω) h
    simpa only [A,dif_pos hj,Bool.not_eq_true] using H

end CondGeoVerif
end CGSource85

-- CGHonestFitOutput
section CGSource86

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

section

variable {Ω : Type} [MeasurableSpace Ω] {d k T n : ℕ}
variable (I : ℕ → Type) [∀ j,MeasurableSpace (I j)] [∀ j,MeasurableSingletonClass (I j)]
  [∀ j,Fintype (I j)] [∀ j,Nonempty (I j)]
variable (G : (j : ℕ) → I j → Vec (k+j) → Vec (cgFitRank k d j))
  (hG : ∀ j i, Measurable (G j i))
variable (F : CGMeasFrame Ω d k) (f : Vec k → Bool) (hf : Measurable f)
  (z : ℝ) (hz : 0 < z)
variable (hk : 1 ≤ k) (hT : k+T≤ d)

set_option maxHeartbeats 1300000 in
theorem cg_protocol_honest_fit_output :
    ∃ choose : cgFitHistory Ω d n T → Fin (T+1), Measurable choose ∧
      ∀ (μ : Measure (Vec d × Bool)) [IsProbabilityMeasure μ], GaussMarginal μ →
      ∀ (B ξ : ℝ), 0 < B → 0 < ξ →
        (∀ j i u, ‖G j i u‖ ≤ B) →
        (∀ j< T, ξ ≤ z/Real.sqrt (cgFitRank k d j)-ξ) →
        (k+T=d ∨ B^2<(T:ℝ)*ξ^2) →
        ∀ w : cgFitHistory Ω d n T,
          (∀ j (hj : j< T) (i : I j),
            let P := cgFramePathAt I G hG F f hf z hz hk hT w j hj.le
            let x := cgHistoryPrefix (by omega : j+1≤ T) w
            frob ((1/(n:ℝ)) • (∑ a,matObs f P (G j i) (x.2 a)) -
              vecStat μ f P (G j i)) ≤ ξ) →
          let j := (choose w).val
          let P := cgFramePathAt I G hG F f hf z hz hk hT w j (by
            have := (choose w).isLt
            omega)
          ∀ i : I j, frob (vecStat μ f P (G j i)) ≤ z+ξ := by
  let stop (j : ℕ) (hj : j< T) (w : cgFitHistory Ω d n T) :=
    cgFitPathStop I G hG F f hf z hz hk hT w j hj
  have hstop (j : ℕ) (hj : j< T) : Measurable (stop j hj) :=
    (cgHonestFitPathStep (n:=n) I G hG F f hf z hz hk hT j hj).hstop.comp
      (cg_protocol_history_prefix_measurable (by omega : j+1≤ T))
  obtain ⟨pick,hpick,hpass,hprev⟩ := cg_protocol_measurable_finite_stop T stop hstop
  refine ⟨pick,hpick,?_⟩
  intro μ _ hμ B ξ hB hξ hγB hrate hdim w hgood j P a
  have hPj : j ≤ T := by
    have := (pick w).isLt
    omega
  by_cases hj : j< T
  · let Q := cgHonestFitPathStep (n:=n) I G hG F f hf z hz hk hT j hj
    let x := cgHistoryPrefix (by omega : j+1≤ T) w
    have hx : x.1 = cgHistoryPrefix hPj w := cg_protocol_fit_path_current (k:=k) hj w
    have stopTrue : Q.stop x=true := hpass w hj
    have H := Q.sound_stop x stopTrue (fun i => vecStat μ f P (G j i)) ξ (fun i => by
      unfold cgFitStat
      rw [hx]
      exact hgood j hj i)
    exact H a
  · have H : j=T := by omega
    have hs : k+T=d := by
      rcases hdim with h|h
      · exact h
      · have nostop (a : ℕ) (ha : a< T) : stop a ha w=false :=
          hprev w a ha (by change a< j; omega)
        have cap := cg_protocol_fit_path_no_stop_count I G hG F f hf z hz hk hT
          μ hμ B ξ hB hξ hγB hrate w nostop hgood
        exact False.elim (h.not_ge cap)
    have hzero : cgFitRank k d j=0 := by unfold cgFitRank; omega
    have H0 (V : Matrix (Fin d) (Fin (cgFitRank k d j)) ℝ) : frob V=0 := by
      revert V
      rw [hzero]
      intro V
      simp [frob]
    rw [H0]
    positivity

end

end CondGeoVerif
end CGSource86

-- CGWeightedGaussianSecond
section CGSource87

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace
namespace CondGeoVerif

theorem cg_protocol_inner_gaussian_second {d : ℕ} (a : Vec d) :
    MemLp (fun x => ⟪a,x⟫) 2 (gauss d) ∧ (∫ x,⟪a,x⟫^2 ∂gauss d) = ‖a‖^2 := by
  let L : StrongDual ℝ (Vec d) := innerSL ℝ a
  have H := IsGaussian.memLp_dual (gauss d) L 2 (by finiteness)
  have V := variance_dual_stdGaussian L
  rw [variance_eq_integral L.continuous.aemeasurable,integral_strongDual_stdGaussian] at V
  exact ⟨H,by simpa only [sub_zero,L,innerSL_apply_norm,innerSL_apply_apply] using V⟩

theorem cg_protocol_weighted_gauss_second {m d : ℕ} (a : Vec m → Vec d)
    (ha : Measurable a) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ u,‖a u‖ ≤ B) :
    let F (z : Vec m × Vec d) := ⟪a z.1,z.2⟫
    MemLp F 2 ((gauss m).prod (gauss d)) ∧
    (∫ z,(F z)^2 ∂((gauss m).prod (gauss d))) ≤ B^2 := by
  intro F
  have hF : Measurable F :=
    (continuous_inner : Continuous (fun z : Vec d × Vec d => ⟪z.1,z.2⟫)).measurable.comp
      ((ha.comp measurable_fst).prodMk measurable_snd)
  let W (z : Vec m × Vec d) := (F z)^2
  have hW : Measurable W := hF.pow_const 2
  have hsec (u : Vec m) : Integrable (fun z => W (u,z)) (gauss d) ∧
      (∫ z,W (u,z) ∂gauss d) = ‖a u‖^2 := by
    have H := cg_protocol_inner_gaussian_second (a u)
    exact ⟨H.1.integrable_sq,H.2⟩
  have hw (u : Vec m) : (∫ z,W (u,z) ∂gauss d) ≤ B^2 := by
    rw [(hsec u).2]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB u) 2
  have hI : Integrable W ((gauss m).prod (gauss d)) := by
    apply (integrable_prod_iff hW.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall (fun u => (hsec u).1),?_⟩
    have H := hW.stronglyMeasurable.norm.integral_prod_right' (ν:=gauss d)
    apply Integrable.of_bound H.aestronglyMeasurable (B^2)
    filter_upwards [] with u
    have e (z : Vec d) : ‖W (u,z)‖ = W (u,z) := Real.norm_of_nonneg (sq_nonneg _)
    have ez : 0 ≤ ∫ z,W (u,z) ∂gauss d := by rw [(hsec u).2]; positivity
    simp_rw [e,Real.norm_of_nonneg ez]
    exact hw u
  refine ⟨(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hI,?_⟩
  change (∫ z,W z ∂((gauss m).prod (gauss d))) ≤ _
  rw [integral_prod W hI]
  simpa using integral_mono hI.integral_prod_left (integrable_const (B^2) (μ:=gauss m)) hw

end CondGeoVerif
end CGSource87

-- CGMatrixDirectionSecond
section CGSource88

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal Matrix RealInnerProductSpace
namespace CondGeoVerif

set_option maxHeartbeats 1300000 in
theorem cg_protocol_matrix_direction_second {d m k r : ℕ} (μ : Measure (Vec d × Bool))
    [IsProbabilityMeasure μ] (hμ : GaussMarginal μ)
    (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m)
    (M : Matrix (Fin d) (Fin r) ℝ)
    (f : Vec k → Bool) (hf : Measurable f)
    (γ : Vec m → Vec r) (hγ : Measurable γ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ u,‖γ u‖ ≤ B) :
    let Z (p : Vec d × Bool) := cgMatrixScore M (matObs f P γ p)
    MemLp Z 2 μ ∧ (∫ p, (Z p - cgMatrixScore M (vecStat μ f P γ))^2 ∂μ) ≤ B^2 * (frob M)^2 := by
  intro Z
  let E := errInd f P
  have heb (p : Vec d × Bool) : 0 ≤ E p ∧ E p ≤ 1 := cg_ind_bounds _
  have hi (i : Fin d) (j : Fin r) : Integrable (fun p => matObs f P γ p i j) μ := by
    have H := cg_protocol_resid_coord_integrable μ hμ P i
    have hm := cg_protocol_param_matObs (fun _ : Vec d × Bool => P) id
      (fun _ _ => measurable_const) measurable_id f hf γ hγ i j
    apply (H.norm.const_mul B).mono' hm.aestronglyMeasurable
    filter_upwards [] with p
    change ‖resid P p.1 i * γ (revealed P p.1) j * E p‖ ≤ B*‖resid P p.1 i‖
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (heb p).1]
    have K := (PiLp.norm_apply_le (γ (revealed P p.1)) j).trans (hB _)
    calc
      _ ≤ ‖resid P p.1 i‖ * ‖γ (revealed P p.1) j‖ :=
        mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (heb p).2
      _ ≤ ‖resid P p.1 i‖*B := mul_le_mul_of_nonneg_left K (norm_nonneg _)
      _ = _ := mul_comm _ _
  let a (u : Vec m) := matVec M (γ u)
  let Q : Matrix (Fin d) (Fin d) ℝ := 1-P*Pᵀ
  let L (p : Vec d × Bool) := ⟪a (revealed P p.1),resid P p.1⟫
  have hz : Measurable Z :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (cg_protocol_param_matObs (fun _ : Vec d × Bool => P) id
        (fun _ _ => measurable_const) measurable_id f hf γ hγ i j).const_mul (M i j)
  have hzi : Integrable Z μ :=
    integrable_finset_sum _ (fun i _ =>
      integrable_finset_sum _ (fun j _ => (hi i j).const_mul (M i j)))
  have hm : (∫ p, Z p ∂μ) = cgMatrixScore M (vecStat μ f P γ) := by
    unfold Z cgMatrixScore
    rw [integral_finset_sum _ (fun i _ =>
      integrable_finset_sum _ (fun j _ => (hi i j).const_mul (M i j)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => (hi i j).const_mul (M i j))]
    simp_rw [integral_const_mul]
    rfl
  have dom (p : Vec d × Bool) : |Z p| ≤ |L p| := by
    have eq : E p * L p = Z p := by
      unfold L a Z cgMatrixScore
      simp only [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change E p * ((∑ j,M i j * γ (revealed P p.1) j) * resid P p.1 i) = _
      simp only [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change _ = M i j * (resid P p.1 i * γ (revealed P p.1) j * E p)
      ring
    rw [← eq, abs_mul, abs_of_nonneg (heb p).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (heb p).2
  have ha : Measurable a := (cg_matVec_continuous M).measurable.comp hγ
  let F (p : Vec d × Bool) := (revealed P p.1,resid P p.1)
  have hF0 : Measurable (fun x : Vec d => (revealed P x,resid P x)) :=
    (cg_matVec_continuous Pᵀ).measurable.prodMk
      (continuous_id.sub ((cg_matVec_continuous P).comp (cg_matVec_continuous Pᵀ))).measurable
  have hF : Measurable F := hF0.comp measurable_fst
  have hLaw : μ.map F = (gauss m).prod ((gauss d).map (matVec Q)) := by
    rw [show F = (fun x : Vec d => (revealed P x,resid P x)) ∘ Prod.fst from rfl,
      ← Measure.map_map hF0 measurable_fst, show μ.map Prod.fst = gauss d from hμ]
    exact cg_protocol_residual_gauss_joint P hP
  let T : Vec m × Vec d → Vec m × Vec d := Prod.map id (matVec Q)
  have hT : Measurable T := measurable_fst.prodMk
      ((cg_matVec_continuous Q).measurable.comp measurable_snd)
  have hLaw' : μ.map F = ((gauss m).prod (gauss d)).map T := by
    rw [hLaw,show ((gauss m).prod (gauss d)).map T =
      ((gauss m).map id).prod ((gauss d).map (matVec Q)) from
        (Measure.map_prod_map _ _ measurable_id (cg_matVec_continuous Q).measurable).symm, Measure.map_id]
  have hs : Qᵀ = Q := (cg_protocol_stiefel_residual_algebra P hP).1
  let a' (u : Vec m) := matVec Q (a u)
  have ha' : Measurable a' := (cg_matVec_continuous Q).measurable.comp ha
  have hQ : Q*Q=Q := (cg_protocol_stiefel_residual_algebra P hP).2.1
  have hb' (u : Vec m) : ‖a' u‖ ≤ frob M * B := by
    refine (cg_protocol_symm_idempotent_contraction Q hs hQ (a u)).trans ?_
    exact (cg_protocol_matrix_action_frob M (γ u)).trans
      (mul_le_mul_of_nonneg_left (hB u) (by unfold frob; positivity))
  let V (p : Vec m × Vec d) := ⟪a p.1,p.2⟫
  have hV : Measurable V := continuous_inner.measurable.comp ((ha.comp measurable_fst).prodMk measurable_snd)
  have hVT : V ∘ T = (fun p : Vec m × Vec d => ⟪a' p.1,p.2⟫) := by
    funext p
    change ⟪a p.1,matVec Q p.2⟫ = ⟪matVec Q (a p.1),p.2⟫
    rw [cg_matVec_adjoint Q (a p.1) p.2,hs]
  obtain ⟨hbi,hbs⟩ := cg_protocol_weighted_gauss_second a' ha' (frob M * B)
    (mul_nonneg (by unfold frob; positivity) hB0) hb'
  have hVi : MemLp V 2 (μ.map F) := by
    have H := memLp_map_measure_iff (μ:=(gauss m).prod (gauss d)) hV.aestronglyMeasurable hT.aemeasurable (p:=2)
    rw [hLaw',H,hVT]
    exact hbi
  have hLi : MemLp L 2 μ := hVi.comp_of_map hF.aemeasurable
  have hZi : MemLp Z 2 μ := hLi.of_le hz.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using dom p)
  have hbL : (∫ p,(L p)^2 ∂μ) ≤ (frob M * B)^2 := by
    change (∫ p,(V (F p))^2 ∂μ) ≤ _
    rw [← integral_map hF.aemeasurable (hV.pow_const 2).aestronglyMeasurable,hLaw',
      integral_map hT.aemeasurable (hV.pow_const 2).aestronglyMeasurable]
    change (∫ p,((V ∘ T) p)^2 ∂((gauss m).prod (gauss d))) ≤ _
    rw [hVT]
    exact hbs
  have hZbound : (∫ p,(Z p)^2 ∂μ) ≤ (frob M * B)^2 := by
    refine (integral_mono hZi.integrable_sq hLi.integrable_sq (fun p => ?_)).trans hbL
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (dom p) 2
  refine ⟨hZi,?_⟩
  have H := variance_eq_sub hZi
  rw [variance_eq_integral hz.aemeasurable,hm] at H
  rw [H]
  calc
    _ ≤ (∫ p,(Z p)^2 ∂μ) := sub_le_self _ (sq_nonneg _)
    _ ≤ (frob M * B)^2 := hZbound
    _ = _ := by ring

end CondGeoVerif
end CGSource88

-- CGMatrixVectorMoment
section CGSource89

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal Matrix RealInnerProductSpace
namespace CondGeoVerif

theorem cg_protocol_matrix_single_score {d r : ℕ} (a : Fin d) (b : Fin r)
    (W : Matrix (Fin d) (Fin r) ℝ) :
    cgMatrixScore (Matrix.single a b (1:ℝ)) W = W a b := by
  classical
  unfold cgMatrixScore
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [Matrix.single_apply_same]
    · intro j _ hj
      rw [Matrix.single_apply_of_col_ne a a (Ne.symm hj),zero_mul]
    · simp
  · intro i _ hi
    simp [Matrix.single_apply_of_row_ne (Ne.symm hi)]
  · simp

theorem cg_protocol_flat_obs_measurable {d m k r : ℕ}
    (P : Matrix (Fin d) (Fin m) ℝ)
    (f : Vec k → Bool) (hf : Measurable f) (γ : Vec m → Vec r) (hγ : Measurable γ) :
    Measurable (fun p : Vec d × Bool => cgFlatten (matObs f P γ p)) := by
  apply (PiLp.continuous_toLp 2 (fun _:Fin (d*r) => ℝ)).measurable.comp
  apply measurable_pi_lambda
  intro i
  exact cg_protocol_param_matObs (fun _ : Vec d × Bool => P) id
    (fun _ _ => measurable_const) measurable_id f hf γ hγ _ _

set_option maxHeartbeats 850000 in
theorem cg_protocol_matrix_vector_moments {d m k r : ℕ} (μ : Measure (Vec d × Bool))
    [IsProbabilityMeasure μ] (hμ : GaussMarginal μ)
    (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m)
    (f : Vec k → Bool) (hf : Measurable f)
    (γ : Vec m → Vec r) (hγ : Measurable γ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ u,‖γ u‖ ≤ B) :
    let ν := μ.map (fun p => cgFlatten (matObs f P γ p))
    MemLp id 2 ν ∧
    (∫ x,x ∂ν) = cgFlatten (vecStat μ f P γ) ∧
    ∀ z : Vec (d*r), (∫ x,⟪z,x-(∫ y,y ∂ν)⟫^2 ∂ν) ≤ B^2*‖z‖^2 := by
  intro ν
  let X (p : Vec d × Bool) := cgFlatten (matObs f P γ p)
  have hX : Measurable X := cg_protocol_flat_obs_measurable P f hf γ hγ
  have hXi : MemLp X 2 μ := by
    apply memLp_piLp_iff.mpr
    intro i
    let j := (finProdFinEquiv : Fin d × Fin r ≃ Fin (d*r)).symm i
    have H := (cg_protocol_matrix_direction_second μ hμ P hP
      (Matrix.single j.1 j.2 (1:ℝ)) f hf γ hγ B hB0 hB).1
    change MemLp (fun p => matObs f P γ p j.1 j.2) 2 μ
    simpa only [cg_protocol_matrix_single_score] using H
  have h2 : MemLp id 2 ν := by
    change MemLp id 2 (μ.map X)
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hX.aemeasurable).mpr hXi
  have hC : (∫ x,x ∂ν) = cgFlatten (vecStat μ f P γ) := by
    ext i
    let A : Vec (d*r) →L[ℝ] ℝ := PiLp.proj 2 (fun _:Fin (d*r) => ℝ) i
    change A (∫ x,id x ∂ν) = _
    rw [← A.integral_comp_comm (h2.integrable (by norm_num))]
    change (∫ x,A x ∂(μ.map X)) = _
    rw [integral_map hX.aemeasurable A.continuous.aestronglyMeasurable]
    rfl
  refine ⟨h2,hC,fun z => ?_⟩
  let M := cgUnflatten (d:=d) (r:=r) z
  have hM : frob M = ‖z‖ := by rw [← cg_protocol_matrix_flat_norm,cg_protocol_matrix_flat_inverse]
  have H := (cg_protocol_matrix_direction_second μ hμ P hP M f hf γ hγ B hB0 hB).2
  rw [hC]
  let g (x : Vec (d*r)) := ⟪z,x-cgFlatten (vecStat μ f P γ)⟫^2
  have hg : Measurable g := by unfold g; fun_prop
  change (∫ x,g x ∂(μ.map X)) ≤ _
  rw [integral_map hX.aemeasurable hg.aestronglyMeasurable]
  unfold g X
  simp only [inner_sub_right,cg_protocol_matrix_flat_inner]
  rw [← hM]
  exact H

end CondGeoVerif
end CGSource89

-- CGNativeNormTest
section CGSource90

open MeasureTheory ProbabilityTheory Set CondGeoVerif
open scoped ENNReal ProbabilityTheory RealInnerProductSpace Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000 in
theorem cg_protocol_native_norm_test {p : ℕ} (hp : 1 ≤ p) {B t : ℝ} (hB : 0 < B) (ht : 0 < t)
    (ν : ProbabilityMeasure (Vec p)) (h2 : MemLp id 2 (ν : Measure (Vec p)))
    (hcov : ∀ v : Vec p,
      ∫ w, (inner ℝ v (w - ∫ w', w' ∂(ν : Measure (Vec p)))) ^ 2 ∂(ν : Measure (Vec p)) ≤
        B ^ 2 * ‖v‖ ^ 2)
    (n : ℕ) (hn : 2 ≤ n) :
    let μ : Vec p := ∫ w, w ∂(ν : Measure (Vec p))
    let Cov : Matrix (Fin p) (Fin p) ℝ := fun a b => ∫ w, (w a - μ a) * (w b - μ b) ∂(ν : Measure (Vec p))
    let U : (Fin n → Vec p) → ℝ := fun W =>
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ i, ∑ j, if i = j then 0 else inner ℝ (W i) (W j)
    let πn : Measure (Fin n → Vec p) := Measure.pi (fun _ : Fin n => (ν : Measure (Vec p)))
    (∫ W, U W ∂πn = ‖μ‖ ^ 2) ∧
    (∫ W, (U W - ‖μ‖ ^ 2) ^ 2 ∂πn =
      4 * (∑ a, ∑ b, μ a * Cov a b * μ b) / n + 2 * (Cov * Cov).trace / ((n : ℝ) * ((n : ℝ) - 1))) ∧
    (512 * B ^ 2 * Real.sqrt p / t ^ 2 ≤ n →
      (‖μ‖ ≤ t / 4 → πn {W | t ^ 2 / 2 < U W} ≤ ENNReal.ofReal (1 / 16)) ∧
      (t < ‖μ‖ → πn {W | U W ≤ t ^ 2 / 2} ≤ ENNReal.ofReal (1 / 16))) := by
  exact CondGeoVerif.norm_test hp hB ht ν h2 hcov n hn
end CGSource90

-- CGMatrixNormTest
section CGSource91

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

noncomputable def cgVecNormStatistic {p n : ℕ} (W : Fin n → Vec p) : ℝ :=
  (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
    ∑ i,∑ j, if i=j then 0 else ⟪W i,W j⟫

theorem cg_protocol_vec_norm_stat_measurable {p n : ℕ} :
    Measurable (cgVecNormStatistic (p:=p) (n:=n)) := by
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  by_cases h : i=j
  · simp [h]
  · simpa only [if_neg h,Function.comp_def] using
      (continuous_inner.measurable.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) :
        Measurable (fun s : Fin n → Vec p => ⟪s i,s j⟫))

set_option maxHeartbeats 850000 in
theorem cg_protocol_matrix_norm_test {d m k r : ℕ} (hp : 1 ≤ d*r)
    (μ : ProbabilityMeasure (Vec d × Bool)) (hμ : GaussMarginal (μ : Measure (Vec d × Bool)))
    (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m)
    (f : Vec k → Bool) (hf : Measurable f) (γ : Vec m → Vec r) (hγ : Measurable γ)
    (B t : ℝ) (hB : 0 < B) (ht : 0 < t) (hγB : ∀ u,‖γ u‖ ≤ B)
    (n : ℕ) (hn : 2 ≤ n) (hnB : 512*B^2*Real.sqrt (d*r) / t^2 ≤ n) :
    let U (s : Fin n → Vec d × Bool) :=
      cgVecNormStatistic (fun i => cgFlatten (matObs f P γ (s i)))
    let V := frob (vecStat (μ : Measure (Vec d × Bool)) f P γ)
    (V ≤ t/4 → sampleLaw μ n {s | t^2/2 < U s} ≤ ENNReal.ofReal (1/16)) ∧
    (t < V → sampleLaw μ n {s | U s ≤ t^2/2} ≤ ENNReal.ofReal (1/16)) := by
  intro U V
  let X (z : Vec d × Bool) := cgFlatten (matObs f P γ z)
  have hX : Measurable X := cg_protocol_flat_obs_measurable P f hf γ hγ
  let ν := μ.map hX.aemeasurable
  let W (s : Fin n → Vec d × Bool) : Fin n → Vec (d*r) := fun i => X (s i)
  have hW : Measurable W := measurable_pi_lambda _ (fun i => hX.comp (measurable_pi_apply i))
  have hmap : (sampleLaw μ n).map W = Measure.pi (fun _ : Fin n => (ν : Measure (Vec (d*r)))) := by
    unfold sampleLaw
    exact Measure.pi_map_pi (fun _ => hX.aemeasurable)
  obtain ⟨h2,hmean,hcov⟩ :=
    cg_protocol_matrix_vector_moments (μ : Measure (Vec d × Bool)) hμ P hP f hf γ hγ B hB.le hγB
  have hm : ‖∫ x,x ∂(ν : Measure (Vec (d*r)))‖ = V := by
    change ‖∫ x,x ∂(Measure.map X (μ : Measure _))‖ = _
    rw [hmean,cg_protocol_matrix_flat_norm]
  have H := cg_protocol_native_norm_test hp hB ht ν h2 hcov n hn
  have H' := H.2.2 (by simpa only [Nat.cast_mul] using hnB)
  have upperSet : MeasurableSet {w : Fin n → Vec (d*r) | t^2/2 < cgVecNormStatistic w} :=
    measurableSet_lt measurable_const cg_protocol_vec_norm_stat_measurable
  have lowerSet : MeasurableSet {w : Fin n → Vec (d*r) | cgVecNormStatistic w ≤ t^2/2} :=
    measurableSet_le cg_protocol_vec_norm_stat_measurable measurable_const
  constructor
  · intro h
    change (sampleLaw μ n) (W ⁻¹' {w | t^2/2 < cgVecNormStatistic w}) ≤ _
    rw [← Measure.map_apply hW upperSet,hmap]
    exact H'.1 (hm.trans_le h)
  · intro h
    change (sampleLaw μ n) (W ⁻¹' {w | cgVecNormStatistic w ≤ t^2/2}) ≤ _
    rw [← Measure.map_apply hW lowerSet,hmap]
    exact H'.2 (h.trans_le hm.ge)

end CondGeoVerif
end CGSource91

-- CGJointVerificationProbes
section CGSource92

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

theorem cg_protocol_matrix_norm_joint {Ω : Type*} [MeasurableSpace Ω] {d m k r n : ℕ}
    (P : Ω → Matrix (Fin d) (Fin m) ℝ)
    (hP : ∀ i j,Measurable (fun ω => P ω i j))
    (f : Vec k → Bool) (hf : Measurable f) (γ : Vec m → Vec r) (hγ : Measurable γ) :
    Measurable (fun x : Ω × (Fin n → Vec d × Bool) =>
      cgVecNormStatistic (fun i => cgFlatten (matObs f (P x.1) γ (x.2 i)))) := by
  apply cg_protocol_vec_norm_stat_measurable.comp
  apply measurable_pi_lambda
  intro i
  apply (PiLp.continuous_toLp 2 (fun _:Fin (d*r) => ℝ)).measurable.comp
  apply measurable_pi_lambda
  intro j
  exact cg_protocol_param_matObs (fun w : Ω × (Fin n → Vec d × Bool) => P w.1)
    (fun w => w.2 i) (fun a b => (hP a b).comp measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd) f hf γ hγ _ _

theorem cg_protocol_scalar_probe_joint {Ω : Type*} [MeasurableSpace Ω] {d m k : ℕ}
    (P : Ω → Matrix (Fin d) (Fin m) ℝ)
    (hP : ∀ i j,Measurable (fun ω => P ω i j))
    (f : Vec k → Bool) (hf : Measurable f) (α : Vec m → ℝ) (hα : Measurable α) (η : ℝ) :
    Measurable (fun w : Ω × (Vec d × Bool) =>
      α (revealed (P w.1) w.2.1)*(errInd f (P w.1) w.2-η)) := by
  let R (w : Ω × (Vec d × Bool)) := revealed (P w.1) w.2.1
  have hu : Measurable R :=
    cg_protocol_param_matVec (fun w : Ω × (Vec d × Bool) => (P w.1)ᵀ)
      (fun w => w.2.1) (fun i j => (hP j i).comp measurable_fst)
      (measurable_fst.comp measurable_snd)
  let A (w : Ω × (Vec d × Bool)) := f (anchorCoords k (R w))
  have hA : Measurable A := hf.comp
    ((cg_matVec_continuous (coordFrame m k)ᵀ).measurable.comp hu)
  have hy : Measurable (fun w : Ω × (Vec d × Bool) => w.2.2) :=
    measurable_snd.comp measurable_snd
  have he : Measurable (fun w : Ω × (Vec d × Bool) => errInd f (P w.1) w.2) := by
    apply cg_ind_measurable.comp
    have H := (measurableSet_eq_fun hy hA).compl
    apply measurable_to_bool
    convert H using 1
    ext w
    change decide (w.2.2 ≠ A w) = true ↔ w.2.2 ≠ A w
    simp only [decide_eq_true_eq]
  exact (hα.comp hu).mul (he.sub_const η)

end CondGeoVerif
end CGSource92

-- CGBoundedScalarTest
section CGSource93

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace CondGeoVerif

theorem cg_protocol_bounded_scalar_tail {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (f : X → ℝ) (hf : Measurable f)
    (bounds : ∀ x,f x ∈ Icc (-1:ℝ) 1) {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) :
    let Q := Measure.pi (fun _ : Fin n => P)
    Q {s | e ≤ cg_holdoutMean f s - ∫ x,f x ∂P} ≤
      ENNReal.ofReal (Real.exp (-(n:ℝ)*e^2/2)) ∧
    Q {s | e ≤ (∫ x,f x ∂P) - cg_holdoutMean f s} ≤
      ENNReal.ofReal (Real.exp (-(n:ℝ)*e^2/2)) := by
  intro Q
  let g (x : X) := (f x+1)/2
  have hg : Measurable g := (hf.add_const 1).div_const 2
  have hb (x : X) : g x ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := bounds x
    exact ⟨by dsimp [g]; linarith,by dsimp [g]; linarith⟩
  have fi : Integrable f P := Integrable.of_mem_Icc (-1) 1 hf.aemeasurable
    (Filter.Eventually.of_forall bounds)
  have HI : (∫ x,g x ∂P) = ((∫ x,f x ∂P)+1)/2 := by
    change (∫ x,(f x+1)/2 ∂P) = _
    simp [div_eq_mul_inv,integral_mul_const,integral_add fi (integrable_const 1)]
  have HM (s : Fin n → X) : cg_holdoutMean g s=(cg_holdoutMean f s+1)/2 := by
    have Hn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold cg_holdoutMean g
    simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    field_simp [Hn]
    <;> ring
  have E₁ : {s : Fin n → X | e ≤ cg_holdoutMean f s - ∫ x,f x ∂P} =
      {s | e/2 ≤ cg_holdoutMean g s - ∫ x,g x ∂P} := by
    ext s
    simp only [Set.mem_setOf_eq,HM,HI]
    constructor <;> intro H <;> linarith
  have E₂ : {s : Fin n → X | e ≤ (∫ x,f x ∂P) - cg_holdoutMean f s} =
      {s | e/2 ≤ (∫ x,g x ∂P) - cg_holdoutMean g s} := by
    ext s
    simp only [Set.mem_setOf_eq,HM,HI]
    constructor <;> intro H <;> linarith
  have U := cg_protocol_real_to_measure_upper Q
    (cg_protocol_holdout_upper P g hg hb hn (e:=e/2) (by positivity))
  have L := cg_protocol_real_to_measure_upper Q
    (cg_protocol_holdout_lower P g hg hb hn (e:=e/2) (by positivity))
  rw [E₁,E₂]
  have C : -2*(n:ℝ)*(e/2)^2 = -(n:ℝ)*e^2/2 := by ring
  exact ⟨by simpa only [C] using U,by simpa only [C] using L⟩

end CondGeoVerif
end CGSource93

-- CGRankZeroDual
section CGSource94

open MeasureTheory
namespace CondGeoVerif

theorem cg_rank_zero_vector_unique (z : Vec 0) : z = 0 := by
  ext i
  exact Fin.elim0 i

theorem cg_rank_zero_dual_objective (η : ℝ) (D : Vec 0 → Bool) (a : ℝ) (g : Vec 0) :
    dualObj η D a g = η*a + max (ind (D 0)-a) 0 := by
  have E : (fun z : Vec 0 => max (ind (D z)-a-inner ℝ g z) 0)
      = fun _ => max (ind (D 0)-a) 0 := by
    funext z
    rw [cg_rank_zero_vector_unique z,cg_rank_zero_vector_unique g]
    simp
  unfold dualObj
  rw [E, integral_const, show (gauss 0).real Set.univ = 1 by simp [Measure.real], one_smul]

theorem cg_rank_zero_dual_min (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (D : Vec 0 → Bool) :
    IsDualMin η D (ind (D 0)) 0 := by
  intro a g
  rw [cg_rank_zero_dual_objective, cg_rank_zero_dual_objective]
  simp only [sub_self, max_self, add_zero]
  let d := ind (D 0)
  by_cases H : d≤ a
  · rw [max_eq_right (sub_nonpos_of_le H)]
    simpa [d] using mul_le_mul_of_nonneg_left H h0
  · have H' : a≤ d := le_of_lt (lt_of_not_ge H)
    rw [max_eq_left (sub_nonneg_of_le H')]
    have K := mul_le_mul_of_nonneg_right h1 (sub_nonneg_of_le H')
    dsimp [d] at H' K
    linarith only [K]

end CondGeoVerif
end CGSource94

-- CGCompactDualFamily
section CGSource95

open MeasureTheory
namespace CondGeoVerif

theorem cg_compact_dual_family_zero {Ω : Type} [MeasurableSpace Ω]
    (D : Ω → Vec 0 → Bool) (HD : Measurable (fun x : Ω × Vec 0 => D x.1 x.2))
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∃ (a : Ω → ℝ) (b : Ω → Vec 0), Measurable a ∧ Measurable b ∧
      (∀ u, 0 ≤ a u ∧ a u ≤ 1) ∧ (∀ u, ‖b u‖ ≤ 4) ∧
      (∀ u, IsDualMin η (D u) (a u) (b u)) := by
  let j (u : Ω) : Ω × Vec 0 := (u,0)
  have hj : Measurable j := (measurable_id : Measurable (id : Ω → Ω)).prodMk
    (measurable_const : Measurable (fun _ : Ω => (0 : Vec 0)))
  have H0 : Measurable (fun u : Ω => D u (0:Vec 0)) := HD.comp hj
  let a (u : Ω) : ℝ := ind (D u 0)
  let b (_ : Ω) : Vec 0 := 0
  have ha : Measurable a := cg_ind_measurable.comp H0
  have hb : Measurable b := measurable_const
  have hα u : 0 ≤ a u ∧ a u ≤ 1 := cg_ind_bounds (D u 0)
  have hγ u : ‖b u‖ ≤ 4 := by
    change ‖(0 : Vec 0)‖ ≤ (4 : ℝ)
    rw [norm_zero]
    norm_num
  have hmin (u : Ω) : IsDualMin η (D u) (a u) (b u) := cg_rank_zero_dual_min η h0 h1 (D u)
  exact ⟨a,b,ha,hb,hα,hγ,hmin⟩

set_option maxHeartbeats 850000 in
theorem cg_compact_dual_family {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {r : ℕ} (D : Ω → Vec r → Bool) (HD : Measurable (fun x : Ω × Vec r => D x.1 x.2))
    {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    ∃ (a : Ω → ℝ) (b : Ω → Vec r), Measurable a ∧ Measurable b ∧
      (∀ u, 0 ≤ a u ∧ a u ≤ 1) ∧ (∀ u, ‖b u‖ ≤ 4) ∧
      (∀ u, IsDualMin η (D u) (a u) (b u)) := by
  cases r with
  | zero => exact cg_compact_dual_family_zero D HD h0.le (by linarith)
  | succ r =>
    obtain ⟨hpoint,hbound,hfamily⟩ :=
      CondGeoVerif.lemma_A_2 (Nat.succ_pos r) h0 h1
    obtain ⟨a,b,ha,hb,hmin⟩ := (hfamily Ω D HD).2.1
    have hD (u : Ω) : Measurable (D u) := by
      let j (x : Vec (r+1)) : Ω × Vec (r+1) := (u,x)
      have hj : Measurable j := (measurable_const : Measurable (fun _ : Vec (r+1) => u)).prodMk
        (measurable_id : Measurable (id : Vec (r+1) → Vec (r+1)))
      exact HD.comp hj
    have B (u : Ω) : 0 ≤ a u ∧ a u ≤ 1 ∧ ‖b u‖ ≤ Real.sqrt (2*Real.pi)*(1+η) :=
      (hpoint (D u) (hD u)).2.2.1 (a u) (b u) (hmin u)
    exact ⟨a,b,ha,hb,fun u => ⟨(B u).1,(B u).2.1⟩,
      fun u => (B u).2.2.trans hbound.le,hmin⟩

end CondGeoVerif
end CGSource95

-- CGProbeDual
section CGSource96

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix
namespace CondGeoVerif

structure CGProbeDual {k m r : ℕ} (f g : Vec k → Bool) (η : ℝ)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ) where
  α : Vec m → ℝ
  γ : Vec m → Vec r
  hα : Measurable α
  hγ : Measurable γ
  hαBound : ∀ u, 0 ≤ α u ∧ α u ≤ 1
  hγBound : ∀ u, ‖γ u‖ ≤ 4
  hmin : ∀ u, IsDualMin η (condDisagree f g C R u) (α u) (γ u)

theorem cg_protocol_condDisagree_measurable {k m r : ℕ} {f g : Vec k → Bool}
    (hf : Measurable f) (hg : Measurable g)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ) :
    Measurable (fun z : Vec m × Vec r => condDisagree f g C R z.1 z.2) := by
  exact cg_protocol_disagree_measurable hf hg C R

set_option maxHeartbeats 850000 in
theorem cg_protocol_probe_dual_exists {k m r : ℕ} {f g : Vec k → Bool}
    (hf : Measurable f) (hg : Measurable g) {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ) :
    Nonempty (CGProbeDual f g η C R) := by
  let D : Vec m → Vec r → Bool := condDisagree f g C R
  have H : Measurable (fun p : Vec m × Vec r => D p.1 p.2) :=
    cg_protocol_condDisagree_measurable hf hg C R
  obtain ⟨a,b,ha,hb,hα,hγ,hmin⟩ := cg_compact_dual_family D H h0 h1
  exact ⟨⟨a,b,ha,hb,hα,hγ,hmin⟩⟩

noncomputable def cg_protocol_probe_dual {k m r : ℕ} {f g : Vec k → Bool}
    (hf : Measurable f) (hg : Measurable g) {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2)
    (C : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin r) (Fin k) ℝ) :
    CGProbeDual f g η C R :=
  Classical.choice (cg_protocol_probe_dual_exists hf hg h0 h1 C R)

end CondGeoVerif
end CGSource96

-- CGProbeBlockTest
section CGSource97

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

noncomputable def cgScalarProbe {d m k : ℕ} (f : Vec k → Bool)
    (P : Matrix (Fin d) (Fin m) ℝ) (α : Vec m → ℝ) (η : ℝ) (p : Vec d × Bool) : ℝ :=
  α (revealed P p.1)*(errInd f P p-η)

noncomputable def cgProbeBlockPass {d m k r n : ℕ} (f : Vec k → Bool)
    (P : Matrix (Fin d) (Fin m) ℝ) (α : Vec m → ℝ) (γ : Vec m → Vec r)
    (η a t : ℝ) (s : CGFitSample d n) : Bool :=
  @decide (cg_holdoutMean (cgScalarProbe f P α η) s ≤ 3*a/4 ∧
    cgVecNormStatistic (fun i => cgFlatten (matObs f P γ (s i))) ≤ t^2/2)
    (Classical.propDecidable _)

theorem cg_protocol_probe_block_pass_measurable {Ω : Type*} [MeasurableSpace Ω] {d m k r n : ℕ}
    (P : Ω → Matrix (Fin d) (Fin m) ℝ) (hP : ∀ a b,Measurable (fun ω => P ω a b))
    (f : Vec k → Bool) (hf : Measurable f) (α : Vec m → ℝ) (hα : Measurable α)
    (γ : Vec m → Vec r) (hγ : Measurable γ) (η a t : ℝ) :
    Measurable (fun w : Ω × CGFitSample d n => cgProbeBlockPass f (P w.1) α γ η a t w.2) := by
  let X := Ω × CGFitSample d n
  let s (w : X) := cg_holdoutMean (cgScalarProbe f (P w.1) α η) w.2
  let v (w : X) := cgVecNormStatistic (fun i => cgFlatten (matObs f (P w.1) γ (w.2 i)))
  have S (i : Fin n) : Measurable (fun w : X => cgScalarProbe f (P w.1) α η (w.2 i)) :=
    (cg_protocol_scalar_probe_joint P hP f hf α hα η).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hs : Measurable s :=
    (Finset.measurable_sum _ fun i _ => S i).div_const _
  have hv : Measurable v := cg_protocol_matrix_norm_joint P hP f hf γ hγ
  have H : MeasurableSet ({w : X | s w ≤ 3*a/4} ∩ {w : X | v w ≤ t^2/2}) :=
    (measurableSet_le hs measurable_const).inter (measurableSet_le hv measurable_const)
  apply measurable_to_bool
  convert H using 1
  ext w
  change (@decide (s w ≤ 3*a/4 ∧ v w ≤ t^2/2) (Classical.propDecidable _)) = true ↔ _
  simp only [decide_eq_true_eq,Set.mem_inter_iff]
  rfl

set_option maxHeartbeats 1300000 in
theorem cg_protocol_probe_block_errors {d m k r n : ℕ}
    (μ : ProbabilityMeasure (Vec d × Bool)) (hμ : GaussMarginal (μ : Measure (Vec d × Bool)))
    (f : Vec k → Bool) (hf : Measurable f) (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m)
    (α : Vec m → ℝ) (hα : Measurable α) (hαb : ∀ u, 0 ≤ α u ∧ α u ≤ 1)
    (γ : Vec m → Vec r) (hγ : Measurable γ) (hγb : ∀ u,‖γ u‖ ≤ 4)
    (η a t : ℝ) (hη : η ∈ Icc (0:ℝ) 1) (ha : 0 < a) (ht : 0 < t)
    (hn : 2≤ n) (hnS : Real.exp (-(n:ℝ)*(a/4)^2/2) ≤ 1/16)
    (hnV : 512*4^2*Real.sqrt ((d*r:ℕ):ℝ)/t^2 ≤ n) :
    let A := scalarStat (μ : Measure (Vec d × Bool)) η f P α
    let V := frob (vecStat (μ : Measure (Vec d × Bool)) f P γ)
    let pass := cgProbeBlockPass (n:=n) f P α γ η a t
    (A ≤ a/2 → V ≤ t/4 → sampleLaw μ n {s | pass s=false} ≤ ENNReal.ofReal (1/8)) ∧
    (a < A ∨ t < V → sampleLaw μ n {s | pass s=true} ≤ ENNReal.ofReal (1/8)) := by
  intro A V pass
  let q := sampleLaw μ n
  let g := cgScalarProbe f P α η
  let x (s : CGFitSample d n) := cg_holdoutMean g s
  let y (s : CGFitSample d n) := cgVecNormStatistic
    (fun i => cgFlatten (matObs f P γ (s i)))
  have hg : Measurable g := by
    have H := cg_protocol_scalar_probe_joint (Ω:=Unit) (fun _ => P)
      (fun _ _ => measurable_const) f hf α hα η
    exact H.comp (measurable_const.prodMk measurable_id (f:=fun _ => ()))
  have hb (p : Vec d × Bool) : g p ∈ Icc (-1:ℝ) 1 := by
    have h := hαb (revealed P p.1)
    have H : 0 ≤ errInd f P p ∧ errInd f P p ≤ 1 := cg_ind_bounds _
    have E : |errInd f P p-η| ≤ 1 := abs_le.mpr
      ⟨by linarith only [H.1,hη.2],by linarith only [H.2,hη.1]⟩
    change -1≤ g p ∧ g p≤ 1
    apply abs_le.mp
    change |α (revealed P p.1)*(errInd f P p-η)| ≤ 1
    rw [abs_mul,abs_of_nonneg h.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans E
  have Hs := cg_protocol_bounded_scalar_tail (μ : Measure (Vec d × Bool)) g hg hb
    (show 0< n by omega) (e:=a/4) (by positivity)
  have SL (h : A ≤ a/2) : q {s | 3*a/4 < x s} ≤ ENNReal.ofReal (1/16) := by
    have H := Hs.1
    change q {s | a/4 ≤ x s-A} ≤ _ at H
    exact (measure_mono (fun s hs => by
      change 3*a/4 < x s at hs
      change a/4 ≤ x s-A
      linarith only [h,hs])).trans (H.trans (ENNReal.ofReal_le_ofReal hnS))
  have SH (h : a < A) : q {s | x s ≤ 3*a/4} ≤ ENNReal.ofReal (1/16) := by
    have H := Hs.2
    change q {s | a/4 ≤ A-x s} ≤ _ at H
    exact (measure_mono (fun s hs => by
      change x s ≤ 3*a/4 at hs
      change a/4 ≤ A-x s
      linarith only [h,hs])).trans (H.trans (ENNReal.ofReal_le_ofReal hnS))
  have HV :
      (V ≤ t/4 → q {s | t^2/2 < y s} ≤ ENNReal.ofReal (1/16)) ∧
      (t < V → q {s | y s ≤ t^2/2} ≤ ENNReal.ofReal (1/16)) := by
    by_cases h : 1 ≤ d*r
    · exact cg_protocol_matrix_norm_test h μ hμ P hP f hf γ hγ 4 t (by norm_num) ht hγb n hn (by simpa only [Nat.cast_mul] using hnV)
    · have h0 : d*r=0 := by omega
      have hy (s : CGFitSample d n) : y s=0 := by
        unfold y cgVecNormStatistic
        have E (i j : Fin n) : ⟪cgFlatten (matObs f P γ (s i)),cgFlatten (matObs f P γ (s j))⟫=0 := by
          rw [PiLp.inner_apply]
          apply Finset.sum_eq_zero
          intro u _
          exact False.elim (by have H := u.isLt; omega)
        simp [E]
      have hV : V=0 := by
        unfold V
        rcases Nat.mul_eq_zero.mp h0 with hd|hr
        · subst d; simp [frob]
        · subst r; simp [frob]
      constructor
      · intro _
        have H : {s | t^2/2 < y s} = ∅ := by
          ext s
          simp only [Set.mem_setOf_eq,hy,Set.mem_empty_iff_false]
          exact ⟨fun h => (not_lt_of_ge (by positivity : 0 ≤ t^2/2)) h,False.elim⟩
        rw [H,measure_empty]
        positivity
      · intro hs
        rw [hV] at hs
        linarith only [hs,ht]
  have passTrue (s : CGFitSample d n) : pass s=true ↔ x s≤ 3*a/4 ∧ y s≤ t^2/2 := by
    change (@decide (x s≤ 3*a/4 ∧ y s≤ t^2/2) (Classical.propDecidable _)) = true ↔ _
    simp only [decide_eq_true_eq]
  have passFalse (s : CGFitSample d n) : pass s=false ↔ 3*a/4< x s ∨ t^2/2< y s := by
    rw [← Bool.not_eq_true,passTrue,not_and_or,not_le,not_le]
  have Hnum : ENNReal.ofReal (1/16)+ENNReal.ofReal (1/16)=ENNReal.ofReal (1/8) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  constructor
  · intro hA hV
    have E : {s | pass s=false} = {s | 3*a/4< x s} ∪ {s | t^2/2< y s} := by
      ext s
      exact passFalse s
    rw [E]
    exact (measure_union_le _ _).trans ((add_le_add (SL hA) (HV.1 hV)).trans_eq Hnum)
  · rintro (hA|hV)
    · exact (measure_mono (fun s hs => ((passTrue s).mp hs).1)).trans
        ((SH hA).trans (ENNReal.ofReal_le_ofReal (by norm_num)))
    · exact (measure_mono (fun s hs => ((passTrue s).mp hs).2)).trans
        ((HV.2 hV).trans (ENNReal.ofReal_le_ofReal (by norm_num)))

end CondGeoVerif
end CGSource97

-- CGSplitTestAmplification
section CGSource98

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_protocol_split_amplify {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {B : Set X} (hB : MeasurableSet B) (hP : P.real B ≤ 1/8)
    {m : ℕ} (hm : 0 < m) :
    (Measure.pi (fun _ : Fin m => P)).real
      {s | 1/2 ≤ cg_holdoutMean (B.indicator (fun _ => (1:ℝ))) s} ≤ Real.exp (-(9/32)*(m:ℝ)) := by
  let f := B.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hB
  have hb (x) : f x ∈ Icc (0:ℝ) 1 := by
    classical
    by_cases h : x ∈ B <;> simp [f,h]
  have hI : (∫ x, f x ∂P) ≤ 1/8 := by
    simpa [f,integral_indicator hB,setIntegral_const,Measure.real] using hP
  have H := cg_protocol_holdout_upper P f hf hb hm (e:=3/8) (by norm_num)
  have hsub : {s : Fin m → X | 1/2 ≤ cg_holdoutMean f s} ⊆
      {s | 3/8 ≤ cg_holdoutMean f s - ∫ x, f x ∂P} := by
    intro x h
    change 1/2 ≤ cg_holdoutMean f x at h
    change 3/8 ≤ cg_holdoutMean f x - ∫ x, f x ∂P
    linarith
  refine ((measureReal_mono hsub).trans H).trans_eq ?_
  congr 1
  ring

theorem cg_protocol_split_amplify_budget {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    let m : ℕ := ⌈(32/9)*Real.log (1/δ)⌉₊
    0 < m ∧ Real.exp (-(9/32)*(m:ℝ)) ≤ δ := by
  intro m
  have hδ : 1 < 1/δ := (lt_div_iff₀ h0).mpr (by linarith)
  have H := Nat.le_ceil ((32/9)*Real.log (1/δ))
  have Hpos : 0 < (32/9)*Real.log (1/δ) := mul_pos (by norm_num) (Real.log_pos hδ)
  refine ⟨by exact_mod_cast Hpos.trans_le H,?_⟩
  have d : Real.exp (-Real.log (1/δ)) = δ := by rw [Real.exp_neg,Real.exp_log (by positivity)]; simp
  rw [← d]
  exact Real.exp_le_exp.mpr (by linarith)

end CondGeoVerif
end CGSource98

-- CGIndependentTestBlocks
section CGSource99

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace CondGeoVerif

def cgBlocks {X : Type*} (m n : ℕ) (s : Fin (m*n) → X) : Fin m → Fin n → X :=
  fun i j => s (finProdFinEquiv (i,j))

def cgUnblocks {X : Type*} (m n : ℕ) (s : Fin m → Fin n → X) : Fin (m*n) → X :=
  fun i => s ((finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).symm i).1
    ((finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).symm i).2

theorem cg_protocol_blocks_measurable {X : Type*} [MeasurableSpace X] (m n : ℕ) :
    Measurable (cgBlocks (X:=X) m n) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => measurable_pi_apply _

theorem cg_protocol_unblocks_measurable {X : Type*} [MeasurableSpace X] (m n : ℕ) :
    Measurable (cgUnblocks (X:=X) m n) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp (measurable_pi_apply _)

theorem cg_protocol_blocks_flat_inverse {X : Type*} (m n : ℕ) :
    cgBlocks (X:=X) m n ∘ cgUnblocks m n = id := by
  funext s i j
  change s ((finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).symm (finProdFinEquiv (i,j))).1
    ((finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n)).symm (finProdFinEquiv (i,j))).2 = s i j
  rw [Equiv.symm_apply_apply]

theorem cg_protocol_unblocks_measure_preserving {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (m n : ℕ) :
    MeasurePreserving (cgUnblocks (X:=X) m n)
      (Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin n => P)))
      (Measure.pi (fun _ : Fin (m*n) => P)) := by
  let L : (Fin m → Fin n → X) → Fin (m*n) → X := cgUnblocks m n
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  have hL : Measurable L := cg_protocol_unblocks_measurable m n
  refine ⟨hL,(Measure.pi_eq (fun s hs => ?_)).symm⟩
  rw [Measure.map_apply hL (MeasurableSet.univ_pi hs)]
  have H : L ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : Fin m => Set.univ.pi (fun j : Fin n => s (e (i,j)))) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi]
    constructor
    · intro h i j
      have K := h (e (i,j))
      change x (e.symm (e (i,j))).1 (e.symm (e (i,j))).2 ∈ s (e (i,j)) at K
      rw [Equiv.symm_apply_apply] at K
      exact K
    · intro h i
      have K := h (e.symm i).1 (e.symm i).2
      have E : e ((e.symm i).1,(e.symm i).2)=i := Equiv.apply_symm_apply _ _
      rw [E] at K
      exact K
  rw [H,Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  calc
    _ = ∏ a : Fin m × Fin n,P (s (e a)) := (Fintype.prod_prod_type _).symm
    _ = _ := e.prod_comp (fun j : Fin (m*n) => P (s j))

theorem cg_protocol_blocks_measure_preserving {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (m n : ℕ) :
    MeasurePreserving (cgBlocks (X:=X) m n)
      (Measure.pi (fun _ : Fin (m*n) => P))
      (Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin n => P))) := by
  have H := cg_protocol_unblocks_measure_preserving P m n
  have hm := cg_protocol_blocks_measurable (X:=X) m n
  refine ⟨hm,?_⟩
  rw [← H.map_eq,Measure.map_map hm H.measurable,
    cg_protocol_blocks_flat_inverse,Measure.map_id]

end CondGeoVerif
end CGSource99

-- CGProbeVotes
section CGSource100

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace CondGeoVerif

noncomputable def cgMajorityPass {X : Type*} {m : ℕ} (a : X→Bool) (s : Fin m→X) : Bool :=
  @decide (1/2 < cg_holdoutMean (fun x => ind (a x)) s) (Classical.propDecidable _)

theorem cg_protocol_majority_pass_true {X : Type*} {m : ℕ} (a : X→Bool) (s : Fin m→X) :
    cgMajorityPass a s=true ↔ 1/2 < cg_holdoutMean (fun x => ind (a x)) s :=
  by
    unfold cgMajorityPass
    simp only [decide_eq_true_eq]

theorem cg_protocol_majority_pass_joint {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {m : ℕ}
    (a : Ω→X→Bool) (ha : Measurable (fun p : Ω×X => a p.1 p.2)) :
    Measurable (fun p : Ω × (Fin m→X) => cgMajorityPass (a p.1) p.2) := by
  let Z (p : Ω × (Fin m→X)) := cg_holdoutMean (fun x => ind (a p.1 x)) p.2
  have H (i : Fin m) : Measurable (fun p : Ω × (Fin m→X) => ind (a p.1 (p.2 i))) :=
    cg_ind_measurable.comp (ha.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd)))
  have hz : Measurable Z := (Finset.measurable_sum _ fun i _ => H i).div_const _
  have E : MeasurableSet {w | (1:ℝ)/2 < Z w} := measurableSet_lt measurable_const hz
  apply measurable_to_bool
  convert E using 1
  ext p
  exact cg_protocol_majority_pass_true (a p.1) p.2

theorem cg_protocol_holdout_mean_compl {X : Type*} (f : X→ℝ) {m : ℕ} (hm : 0 < m)
    (s : Fin m→X) :
    cg_holdoutMean (fun x => 1-f x) s = 1-cg_holdoutMean f s := by
  have hnR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold cg_holdoutMean
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [hnR]
  <;> ring

theorem cg_protocol_majority_pass_good {X : Type*} [MeasurableSpace X] (Q : Measure X)
    [IsProbabilityMeasure Q] (a : X→Bool) (ha : Measurable a)
    (h : Q {x | a x=false} ≤ ENNReal.ofReal (1/8)) {m : ℕ} (hm : 0< m) :
    (Measure.pi (fun _ : Fin m => Q)) {s | cgMajorityPass a s=false} ≤
      ENNReal.ofReal (Real.exp (-(9/32)*(m:ℝ))) := by
  let Bad := {x | a x=false}
  have hB : MeasurableSet Bad := ha (measurableSet_singleton false)
  have hr : Q.real Bad ≤ 1/8 := by
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa [Measure.real] using H
  have H := cg_protocol_real_to_measure_upper (Measure.pi (fun _ : Fin m => Q))
    (cg_protocol_split_amplify Q hB hr hm)
  refine (measure_mono (fun s hs => ?_)).trans H
  change cgMajorityPass a s=false at hs
  have bad : ¬ cgMajorityPass a s=true := by simp [hs]
  rw [cg_protocol_majority_pass_true,not_lt] at bad
  have E : Bad.indicator (fun _ => (1:ℝ)) = fun x => 1-ind (a x) := by
    funext x
    cases hx : a x <;> simp [Bad,ind,hx]
  change 1/2 ≤ cg_holdoutMean (Bad.indicator (fun _ => (1:ℝ))) s
  rw [E,cg_protocol_holdout_mean_compl _ hm]
  linarith only [bad]

theorem cg_protocol_majority_pass_bad {X : Type*} [MeasurableSpace X] (Q : Measure X)
    [IsProbabilityMeasure Q] (a : X→Bool) (ha : Measurable a)
    (h : Q {x | a x=true} ≤ ENNReal.ofReal (1/8)) {m : ℕ} (hm : 0< m) :
    (Measure.pi (fun _ : Fin m => Q)) {s | cgMajorityPass a s=true} ≤
      ENNReal.ofReal (Real.exp (-(9/32)*(m:ℝ))) := by
  let Bad := {x | a x=true}
  have hB : MeasurableSet Bad := ha (measurableSet_singleton true)
  have hr : Q.real Bad ≤ 1/8 := by
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa [Measure.real] using H
  have H := cg_protocol_real_to_measure_upper (Measure.pi (fun _ : Fin m => Q))
    (cg_protocol_split_amplify Q hB hr hm)
  refine (measure_mono (fun s hs => ?_)).trans H
  change cgMajorityPass a s=true at hs
  have E : Bad.indicator (fun _ => (1:ℝ)) = fun x => ind (a x) := by
    funext x
    cases hx : a x <;> simp [Bad,ind,hx]
  change 1/2 ≤ cg_holdoutMean (Bad.indicator (fun _ => (1:ℝ))) s
  rw [E]
  exact ((cg_protocol_majority_pass_true a s).mp hs).le

noncomputable def cgAllVotesPass {X I : Type*} {m : ℕ}
    (a : I→X→Bool) (s : Fin m→X) : Bool :=
  @decide (∀ i,cgMajorityPass (a i) s=true) (Classical.propDecidable _)

theorem cg_protocol_all_votes_pass_true {X I : Type*} {m : ℕ}
    (a : I→X→Bool) (s : Fin m→X) :
    cgAllVotesPass a s=true ↔ ∀ i,cgMajorityPass (a i) s=true :=
  by
    unfold cgAllVotesPass
    simp only [decide_eq_true_eq]

theorem cg_protocol_all_votes_pass_joint {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Fintype I] {m : ℕ}
    (a : I→Ω→X→Bool) (ha : ∀ i, Measurable (fun p : Ω × X => a i p.1 p.2)) :
    Measurable (fun p : Ω × (Fin m→X) => cgAllVotesPass (fun i => a i p.1) p.2) := by
  let L (i : I) := {w : Ω × (Fin m→X) | cgMajorityPass (a i w.1) w.2=true}
  have hm (i : I) : MeasurableSet (L i) :=
    (cg_protocol_majority_pass_joint (a i) (ha i)) (measurableSet_singleton true)
  apply measurable_to_bool
  have E : (fun p : Ω × (Fin m→X) => cgAllVotesPass (fun i => a i p.1) p.2) ⁻¹' ({true} : Set Bool) =
      ⋂ i,L i := by
    ext p
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter]
    exact cg_protocol_all_votes_pass_true _ _
  rw [E]
  exact MeasurableSet.iInter hm

theorem cg_protocol_all_votes_pass_good {X I : Type*} [MeasurableSpace X] [Fintype I]
    (Q : Measure X) [IsProbabilityMeasure Q] (a : I→X→Bool) (ha : ∀ i,Measurable (a i))
    (h : ∀ i,Q {x | a i x=false} ≤ ENNReal.ofReal (1/8)) {m : ℕ} (hm : 0< m) :
    (Measure.pi (fun _ : Fin m => Q)) {s | cgAllVotesPass a s=false} ≤
      ENNReal.ofReal ((Fintype.card I:ℝ)*Real.exp (-(9/32)*(m:ℝ))) := by
  let M := Measure.pi (fun _ : Fin m => Q)
  let A (i : I) := {s : Fin m→X | cgMajorityPass (a i) s=false}
  let b := Real.exp (-(9/32)*(m:ℝ))
  have E : {s | cgAllVotesPass a s=false} = ⋃ i,A i := by
    ext s
    simp only [Set.mem_setOf_eq,← Bool.not_eq_true,cg_protocol_all_votes_pass_true,
      Set.mem_iUnion, A]
    push_neg
    rfl
  change M {s | cgAllVotesPass a s=false} ≤ _
  rw [E]
  calc
    _ ≤ ∑ j : I,M (A j) := measure_iUnion_fintype_le M A
    _ ≤ ∑ _j : I,ENNReal.ofReal b :=
      Finset.sum_le_sum (fun j _ => cg_protocol_majority_pass_good Q (a j) (ha j) (h j) hm)
    _ = _ := by
      change ∑ _ : I,ENNReal.ofReal b = ENNReal.ofReal ((Fintype.card I:ℝ)*b)
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]

theorem cg_protocol_all_votes_pass_bad {X I : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (a : I→X→Bool) (i : I) (ha : Measurable (a i))
    (h : Q {x | a i x=true} ≤ ENNReal.ofReal (1/8)) {m : ℕ} (hm : 0< m) :
    (Measure.pi (fun _ : Fin m => Q)) {s | cgAllVotesPass a s=true} ≤
      ENNReal.ofReal (Real.exp (-(9/32)*(m:ℝ))) :=
  (measure_mono (fun s hs => (cg_protocol_all_votes_pass_true a s).mp hs i)).trans
    (cg_protocol_majority_pass_bad Q (a i) ha h hm)

end CondGeoVerif
end CGSource100

-- CGGenericFrameScreen
section CGSource101

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

theorem cg_protocol_unit_section {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (F : Unit × X → Y) (hF : Measurable F) : Measurable (fun x => F ((),x)) := by
  let U (x : X) : Unit × X := ((),x)
  have hU : Measurable U := measurable_const.prodMk measurable_id
  exact hF.comp hU

noncomputable def cgGenericFrameScreen {I : Type*} {d m k r n l : ℕ}
    (f : Vec k→Bool) (α : I→Vec m→ℝ) (γ : I→Vec m→Vec r)
    (η a t : ℝ) (P : Matrix (Fin d) (Fin m) ℝ) (s : CGFitSample d (l*n)) : Bool :=
  cgAllVotesPass (fun i => cgProbeBlockPass f P (α i) (γ i) η a t) (cgBlocks l n s)

theorem cg_protocol_generic_frame_screen_joint
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {d m k r n l : ℕ}
    (f : Vec k→Bool) (hf : Measurable f) (α : I→Vec m→ℝ) (hα : ∀ i, Measurable (α i))
    (γ : I→Vec m→Vec r) (hγ : ∀ i, Measurable (γ i)) (η a t : ℝ)
    (P : Ω→Matrix (Fin d) (Fin m) ℝ) (hP : ∀ i j,Measurable (fun ω => P ω i j)) :
    Measurable (fun w : Ω × CGFitSample d (l*n) =>
      cgGenericFrameScreen (n:=n) (l:=l) f α γ η a t (P w.1) w.2) := by
  let c (i : I) (ω : Ω) : CGFitSample d n→Bool :=
    cgProbeBlockPass f (P ω) (α i) (γ i) η a t
  have H (i : I) : Measurable (fun p : Ω × CGFitSample d n => c i p.1 p.2) :=
    cg_protocol_probe_block_pass_measurable P hP f hf (α i) (hα i) (γ i) (hγ i) η a t
  have Y := cg_protocol_all_votes_pass_joint (m:=l) c H
  let U (w : Ω × CGFitSample d (l*n)) : Ω × (Fin l→CGFitSample d n) := (w.1,cgBlocks l n w.2)
  have hU : Measurable U :=
    measurable_fst.prodMk ((cg_protocol_blocks_measurable (X:=Vec d × Bool) l n).comp measurable_snd)
  have E : (fun w : Ω × CGFitSample d (l*n) =>
      cgGenericFrameScreen (n:=n) (l:=l) f α γ η a t (P w.1) w.2) =
      (fun p : Ω × (Fin l→CGFitSample d n) => cgAllVotesPass (fun i => c i p.1) p.2) ∘ U := rfl
  rw [E]
  exact Y.comp hU

theorem cg_protocol_generic_frame_screen_measurable
    {I : Type*} [Fintype I] {d m k r n l : ℕ}
    (f : Vec k→Bool) (hf : Measurable f) (α : I→Vec m→ℝ) (hα : ∀ i, Measurable (α i))
    (γ : I→Vec m→Vec r) (hγ : ∀ i, Measurable (γ i)) (η a t : ℝ)
    (P : Matrix (Fin d) (Fin m) ℝ) :
    Measurable (cgGenericFrameScreen (n:=n) (l:=l) f α γ η a t P) := by
  let F (w : Unit × CGFitSample d (l*n)) := cgGenericFrameScreen (n:=n) (l:=l) f α γ η a t P w.2
  have H : Measurable F := cg_protocol_generic_frame_screen_joint (Ω:=Unit) (I:=I)
    (d:=d) (m:=m) (k:=k) (r:=r) (n:=n) (l:=l) f hf α hα γ hγ η a t (fun _ => P)
    (fun _ _ => measurable_const)
  have E : cgGenericFrameScreen (n:=n) (l:=l) f α γ η a t P = (fun x => F ((),x)) := rfl
  rw [E]
  exact cg_protocol_unit_section F H

set_option maxHeartbeats 850000 in
theorem cg_protocol_generic_frame_screen_wrong
    {I : Type*} [Fintype I] {d m k r n l : ℕ}
    (f : Vec k→Bool) (hf : Measurable f) (α : I→Vec m→ℝ) (hα : ∀ i, Measurable (α i))
    (γ : I→Vec m→Vec r) (hγ : ∀ i, Measurable (γ i))
    (hαb : ∀ i u,0≤ α i u ∧ α i u≤ 1) (hγb : ∀ i u,‖γ i u‖≤ 4)
    (η a t : ℝ) (hη : η∈Icc (0:ℝ) 1) (P : Matrix (Fin d) (Fin m) ℝ) (hP : P∈stiefel d m)
    (μ : ProbabilityMeasure (Vec d × Bool)) (hμ : GaussMarginal (μ : Measure (Vec d × Bool)))
    (ha : 0< a) (ht : 0< t) (hn : 2≤ n) (hl : 0< l)
    (hnS : Real.exp (-(n:ℝ)*(a/4)^2/2)≤ 1/16)
    (hnV : 512*4^2*Real.sqrt ((d*r:ℕ):ℝ)/t^2 ≤ n) :
    let A (i : I) := scalarStat (μ : Measure (Vec d × Bool)) η f P (α i)
    let V (i : I) := frob (vecStat (μ : Measure (Vec d × Bool)) f P (γ i))
    let pass := cgGenericFrameScreen (n:=n) (l:=l) f α γ η a t P
    ((∀ i,A i≤ a/2 ∧ V i≤ t/4) →
       sampleLaw μ (l*n) {s | pass s=false}≤
        ENNReal.ofReal ((Fintype.card I:ℝ)*Real.exp (-(9/32)*(l:ℝ)))) ∧
    ((∃ i,a< A i ∨ t< V i) →
       sampleLaw μ (l*n) {s | pass s=true}≤ ENNReal.ofReal (Real.exp (-(9/32)*(l:ℝ)))) := by
  intro A V pass
  let c (i : I) : CGFitSample d n→Bool := cgProbeBlockPass f P (α i) (γ i) η a t
  let Q := sampleLaw μ n
  let head (s : Fin l→CGFitSample d n) := cgAllVotesPass c s
  have hC (i : I) : Measurable (c i) := by
    let F (w : Unit × CGFitSample d n) := cgProbeBlockPass (n:=n) f P (α i) (γ i) η a t w.2
    have H : Measurable F := cg_protocol_probe_block_pass_measurable (d:=d) (m:=m)
      (k:=k) (r:=r) (n:=n) (Ω:=Unit) (fun _ => P) (fun _ _ => measurable_const)
      f hf (α i) (hα i) (γ i) (hγ i) η a t
    have E : c i = (fun x => F ((),x)) := rfl
    rw [E]
    exact cg_protocol_unit_section F H
  have hh : Measurable head := by
    let F (w : Unit × (Fin l→CGFitSample d n)) := cgAllVotesPass c w.2
    have H : Measurable F := cg_protocol_all_votes_pass_joint (m:=l) (Ω:=Unit) (fun i _ => c i)
      (fun i => (hC i).comp measurable_snd)
    have E : head = (fun s => F ((),s)) := rfl
    rw [E]
    exact cg_protocol_unit_section F H
  have hQ : IsProbabilityMeasure Q := by unfold Q sampleLaw; infer_instance
  have holder (i : I) :
      (A i≤ a/2 → V i≤ t/4 → Q {s | c i s=false}≤ ENNReal.ofReal (1/8)) ∧
      (a< A i ∨ t< V i → Q {s | c i s=true}≤ ENNReal.ofReal (1/8)) :=
    cg_protocol_probe_block_errors μ hμ f hf P hP (α i) (hα i) (hαb i)
      (γ i) (hγ i) (hγb i) η a t hη ha ht hn hnS hnV
  have move (b : Bool) : sampleLaw μ (l*n) {s | pass s=b} =
      (Measure.pi (fun _ : Fin l => Q)) {s | head s=b} := by
    have measB : MeasurableSet {s | head s=b} := hh (measurableSet_singleton b)
    have H := cg_protocol_blocks_measure_preserving (μ : Measure (Vec d × Bool)) l n
    change (sampleLaw μ (l*n)) ((cgBlocks l n) ⁻¹' {s | head s=b}) = _
    rw [← Measure.map_apply H.measurable measB]
    exact congrArg (fun M : Measure (Fin l→CGFitSample d n) => M {s | head s=b}) H.map_eq
  constructor
  · intro h
    rw [move]
    exact cg_protocol_all_votes_pass_good Q c hC (fun i => (holder i).1 (h i).1 (h i).2) hl
  · rintro ⟨i,h⟩
    rw [move]
    exact cg_protocol_all_votes_pass_bad Q c i (hC i) ((holder i).2 h) hl

end CondGeoVerif
end CGSource101

-- CGFiniteProbeBook
section CGSource102

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

abbrev CGResidualRank (k d m : ℕ) := min k (d-m)
abbrev CGCoefficientMatrix (k d m : ℕ) := Matrix (Fin (m+CGResidualRank k d m)) (Fin k) ℝ

structure CGCoefCover {k : ℕ} (F₀ : Finset (Vec k → Bool)) (d m : ℕ) (σ : ℝ) where
  T : Finset (CGCoefficientMatrix k d m)
  ne : T.Nonempty
  valid : (↑T : Set _) ⊆ stiefel (m+CGResidualRank k d m) k
  covers : ∀ g∈F₀, ∀ P : Matrix (Fin d) (Fin m) ℝ, P ∈ stiefel d m →
    ∀ W ∈ stiefel d k, ∃ Z ∈ T, ∃ N : Matrix (Fin d) (Fin (CGResidualRank k d m)) ℝ,
      N ∈ stiefel d (CGResidualRank k d m) ∧ Pᵀ*N=0 ∧
        cgDisagreement (frameRule g W) (frameRule g
          (P*cgTopRows (m:=m) (r:=CGResidualRank k d m) Z+
            N*cgBottomRows (m:=m) (r:=CGResidualRank k d m) Z)) ≤ σ

structure CGProbeBook {k : ℕ} (F₀ : Finset (Vec k → Bool)) (d N : ℕ) (σ D : ℝ) where
  cover : ∀ m : ℕ, k≤ m → CGCoefCover F₀ d m σ
  count : ∀ m (h : k≤ m), m≤ N → ((F₀.card * (cover m h).T.card : ℕ):ℝ) ≤ D

theorem cg_protocol_probe_book_exists {k : ℕ} (F₀ : Finset (Vec k → Bool)) (h₀ : F₀.Nonempty)
    (hf : ∀ g∈F₀,Measurable g) {σ : ℝ} (hσ : 0< σ) (N : ℕ) :
    ∃ D : ℝ, 1≤ D ∧ ∀ d : ℕ, Nonempty (CGProbeBook F₀ d N σ D) := by
  classical
  obtain ⟨C,hC,H⟩ := cg_protocol_finite_comparator_probes F₀ hf hσ
  let D := (F₀.card:ℝ)*(C^((N+k)*k)+1)
  have fcard : (1:ℝ)≤ F₀.card := by exact_mod_cast h₀.card_pos
  have HC : (1:ℝ)≤ C^((N+k)*k) := one_le_pow₀ hC
  refine ⟨D,?_,fun d => ?_⟩
  · have K := mul_le_mul_of_nonneg_right fcard (show 0≤ C^((N+k)*k)+1 by positivity)
    dsimp [D]
    nlinarith only [K,HC]
  have hCOV (m : ℕ) (hkm : k≤ m) :
      ∃ V : CGCoefCover F₀ d m σ, (V.T.card:ℝ) ≤ C^((m+CGResidualRank k d m)*k)+1 := by
    obtain ⟨T,hT,hcount',hcover⟩ := H d m
    let W := coordFrame (m+CGResidualRank k d m) k
    have hW : W ∈ stiefel (m+CGResidualRank k d m) k :=
      cg_corr_coord_stiefel (hkm.trans (Nat.le_add_right _ _))
    let S := insert W T
    have hS : (↑S : Set _) ⊆ stiefel (m+CGResidualRank k d m) k := by
      intro A hA
      rcases Finset.mem_insert.mp hA with rfl|hA
      · exact hW
      · exact hT hA
    refine ⟨⟨S,Finset.insert_nonempty _ _,hS,?_⟩,?_⟩
    · intro g hg P hP U hU
      obtain ⟨Z,hZ,N,hN,hPN,h⟩ := hcover g hg P hP U hU
      exact ⟨Z,Finset.mem_insert_of_mem hZ,N,hN,hPN,h⟩
    · have H0 : (S.card:ℝ)≤(T.card:ℝ)+1 := by exact_mod_cast Finset.card_insert_le (a:=W) (s:=T)
      exact H0.trans (by linarith only [hcount'])
  choose cover bound using hCOV
  refine ⟨⟨cover,?_⟩⟩
  intro m hm hmN
  push_cast
  have H := bound m hm
  have hE : C^((m+CGResidualRank k d m)*k) ≤ C^((N+k)*k) := by
    exact pow_le_pow_right₀ hC (Nat.mul_le_mul_right k (Nat.add_le_add hmN (min_le_left _ _)))
  exact mul_le_mul_of_nonneg_left (H.trans (by linarith only [hE])) (by positivity)

noncomputable def cgProbeIxEquiv {k d m : ℕ} (F₀ : Finset (Vec k → Bool)) (T : Finset (CGCoefficientMatrix k d m)) :
    Fin (F₀.card*T.card) ≃ F₀ × T :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr F₀.equivFin.symm T.equivFin.symm)

noncomputable def cgBookProbeDual {k d m : ℕ} {F₀ : Finset (Vec k → Bool)}
    (T : Finset (CGCoefficientMatrix k d m)) (f : F₀)
    (hf : ∀ g∈F₀,Measurable g) {η : ℝ} (hη0 : 0< η) (hη1 : η< 1/2)
    (i : Fin (F₀.card*T.card)) :
    let p := cgProbeIxEquiv F₀ T i
    CGProbeDual f.val p.1.val η
      (cgTopRows (m:=m) (r:=CGResidualRank k d m) p.2.val)
      (cgBottomRows (m:=m) (r:=CGResidualRank k d m) p.2.val) :=
  cg_protocol_probe_dual (hf _ f.property) (hf _ (cgProbeIxEquiv F₀ T i).1.property) hη0 hη1 _ _

end CondGeoVerif
end CGSource102

-- CGExactCrossRuleLift
section CGSource103

open MeasureTheory ProbabilityTheory Set Metric CondGeoVerif ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
set_option autoImplicit false
set_option maxHeartbeats 1300000 in
theorem cg_protocol_checked_cross_rule_lift {d m K : ℕ} (hK : 1 ≤ K) (hKm : K ≤ m) (hmd : m ≤ d) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1 / 2) (f g : Vec K → Bool) (hf : Measurable f) (hg : Measurable g)
    (hJ : ∀ A : Matrix (Fin K) (Fin K) ℝ, IsContraction A → Jprog 1 f g A η ≤ 0)
    (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m) (C : Matrix (Fin m) (Fin K) ℝ)
    (R : Matrix (Fin (min K (d - m))) (Fin K) ℝ) (hCR : Cᵀ * C + Rᵀ * R = 1)
    (α : Vec m → ℝ) (γ : Vec m → Vec (min K (d - m))) (hα : Measurable α) (hγ : Measurable γ)
    (hdual : ∀ u, IsDualMin η (condDisagree f g C R u) (α u) (γ u))
    (μ : ProbabilityMeasure (Vec d × Bool)) (hμ : GaussMarginal (μ : Measure (Vec d × Bool)))
    (N : Matrix (Fin d) (Fin (min K (d - m))) ℝ) (hN : N ∈ stiefel d (min K (d - m)))
    (hPN : Pᵀ * N = 0) :
    risk (μ : Measure (Vec d × Bool)) (frameRule f (P * coordFrame m K)) -
        risk (μ : Measure (Vec d × Bool)) (frameRule g (P * C + N * R))
      ≤ 2 * scalarStat (μ : Measure (Vec d × Bool)) η f P α +
        2 * Real.sqrt K * frob (vecStat (μ : Measure (Vec d × Bool)) f P γ) := by
  exact CondGeoVerif.eq_A_2 hK hKm hmd hη0 hη1 f g hf hg hJ P hP C R hCR α γ hα hγ hdual μ hμ N hN hPN
end CGSource103

-- CGMassAllocation
section CGSource104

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

end CGSource104

-- CGGapBounds
section CGSource105

open MeasureTheory Set

namespace CondGeoVerif

noncomputable def cgDisagreementSectionMass {k : ℕ} (f g : Vec k → Bool)
    (A : Matrix (Fin k) (Fin k) ℝ) (u : Vec k) : ℝ :=
  (gauss k).real {z | Dfga f g A u z = true}

theorem cg_disagreement_section_measurable {k : ℕ} (f g : Vec k → Bool)
    (hf : Measurable f) (hg : Measurable g) (A : Matrix (Fin k) (Fin k) ℝ) :
    Measurable (cgDisagreementSectionMass f g A) := by
  let S : Set (Vec k × Vec k) := {w | Dfga f g A w.1 w.2 = true}
  have hS : MeasurableSet S := (cg_Dfga_joint f g hf hg A) (measurableSet_singleton true)
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (ν := gauss k) hS)

theorem cg_disagreement_section_bounds {k : ℕ} (f g : Vec k → Bool)
    (A : Matrix (Fin k) (Fin k) ℝ) (u : Vec k) :
    0 ≤ cgDisagreementSectionMass f g A u ∧ cgDisagreementSectionMass f g A u ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  calc
    _ ≤ (gauss k).real univ := measureReal_mono (subset_univ _)
    _ = 1 := by simp

set_option maxHeartbeats 800000 in
theorem cg_Jprog_zero_abs {k : ℕ} (f g : Vec k → Bool)
    (hf : Measurable f) (hg : Measurable g) (A : Matrix (Fin k) (Fin k) ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    Jprog 0 f g A η = η - (∫ u, |cgDisagreementSectionMass f g A u - η| ∂(gauss k)) := by
  let p := cgDisagreementSectionMass f g A
  have hp := cg_disagreement_section_measurable f g hf hg A
  have habs : Integrable (fun u => |p u - η|) (gauss k) := by
    apply Integrable.of_bound ((hp.sub measurable_const).abs.aestronglyMeasurable) 1
    filter_upwards [] with u
    rw [Real.norm_eq_abs, abs_abs]
    change |p u - η| ≤ 1
    have h : 0 ≤ p u ∧ p u ≤ 1 := cg_disagreement_section_bounds f g A u
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hpoint (u : Vec k) : 2 * Mprog 0 η (Dfga f g A u) - p u = η - |p u - η| := by
    have hm : Measurable (Dfga f g A u) := (cg_Dfga_joint f g hf hg A).comp
      (measurable_const.prodMk measurable_id : Measurable (fun z : Vec k => (u,z)))
    have hmass : Mprog 0 η (Dfga f g A u) = min η (p u) :=
      cg_mass_allocation_value hη0 hη1 hm
    rw [hmass]
    by_cases h : η ≤ p u
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · have h' := (le_of_not_ge h)
      rw [min_eq_right h', abs_of_nonpos (sub_nonpos.mpr h')]
      ring
  change (∫ u, 2 * Mprog 0 η (Dfga f g A u) - p u ∂(gauss k)) = _
  simp_rw [hpoint]
  rw [integral_sub (integrable_const _) habs]
  simp [p]

theorem cg_Jprog_zero_nonpositive_iff {k : ℕ} (f g : Vec k → Bool)
    (hf : Measurable f) (hg : Measurable g) (A : Matrix (Fin k) (Fin k) ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    Jprog 0 f g A η ≤ 0 ↔ η ≤ ∫ u, |cgDisagreementSectionMass f g A u - η| ∂(gauss k) := by
  rw [cg_Jprog_zero_abs f g hf hg A hη0 hη1, sub_nonpos]

end CondGeoVerif

end CGSource105

-- CGRiskTransfer
section CGSource106

open MeasureTheory Set

namespace CondGeoVerif

noncomputable def cgRisk {d : ℕ} (Q : Measure (Vec d × Bool)) (h : Vec d → Bool) : ℝ :=
  Q.real {z | h z.1 ≠ z.2}

/-- Under an arbitrary label law with Gaussian features, changing a classifier
can alter its true error by no more than its Gaussian disagreement. -/
theorem cg_risk_le_of_disagreement {d : ℕ} (Q : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] (hQ : Q.map Prod.fst = gauss d)
    {f g : Vec d → Bool} (hf : Measurable f) (hg : Measurable g) :
    cgRisk Q f ≤ cgRisk Q g + (gauss d).real {x | f x ≠ g x} := by
  let A : Set (Vec d × Bool) := {z | g z.1 ≠ z.2}
  let B : Set (Vec d) := {x | f x ≠ g x}
  have hB : MeasurableSet B := (measurableSet_eq_fun hf hg).compl
  have hh : {z | f z.1 ≠ z.2} ⊆ A ∪ Prod.fst ⁻¹' B := by
    intro z hz
    by_cases hfg : f z.1 = g z.1
    · exact Or.inl (fun ha => hz (hfg.trans ha))
    · exact Or.inr hfg
  have h := (measure_mono (μ := Q) hh).trans (measure_union_le A (Prod.fst ⁻¹' B))
  have top : Q A + Q (Prod.fst ⁻¹' B) ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have h1 := ENNReal.toReal_mono top h
  have hm : Q (Prod.fst ⁻¹' B) = gauss d B := by
    rw [← hQ, Measure.map_apply measurable_fst hB]
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hm] at h1
  exact h1

theorem cg_risk_abs_le_disagreement {d : ℕ} (Q : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] (hQ : Q.map Prod.fst = gauss d)
    {f g : Vec d → Bool} (hf : Measurable f) (hg : Measurable g) :
    |cgRisk Q f - cgRisk Q g| ≤ (gauss d).real {x | f x ≠ g x} := by
  have h1 := cg_risk_le_of_disagreement Q hQ hf hg
  have h2 := cg_risk_le_of_disagreement Q hQ hg hf
  have heq : {x | g x ≠ f x} = {x | f x ≠ g x} := by ext x; exact ne_comm
  rw [heq] at h2
  exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩

/-- Deterministic empirical minimization bound. The approximation and sampling
errors contribute separately; no assumption on realizability is needed. -/
theorem cg_empirical_selection {I : Type*} (R T : I → ℝ) (H : Set I)
    {w : I} (hw : w ∈ H) (hmin : ∀ i ∈ H, T w ≤ T i)
    {ε : ℝ} (hclose : ∀ i ∈ H, |T i - R i| ≤ ε) :
    ∀ i ∈ H, R w ≤ R i + 2 * ε := by
  intro i hi
  have h1 := (abs_le.mp (hclose w hw)).1
  have h2 := (abs_le.mp (hclose i hi)).2
  linarith only [h1, h2, hmin i hi]

end CondGeoVerif

end CGSource106

-- CGProtocolLabelLaw
section CGSource107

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
end CGSource107

-- CGConstantCertificate
section CGSource108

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

end CGSource108

-- CGConstantMassart
section CGSource109

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_protocol_massart_real {d : ℕ} (P : Measure (Vec d × Bool))
    (h : Vec d → Bool) {η : ℝ} (h0 : 0 ≤ η) (hM : IsMassart P h η)
    {T : Set (Vec d)} (hT : MeasurableSet T) :
    P.real {x | h x.1 ≠ x.2 ∧ x.1 ∈ T} ≤ η * (gauss d).real T := by
  have H := hM T hT
  have htop : ENNReal.ofReal η * gauss d T ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have L := ENNReal.toReal_mono htop H
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal h0] at L
  simpa [Measure.real,ne_comm,and_comm] using L

theorem cg_protocol_param_disagreement_real {d : ℕ} (P : Measure (Vec d × Bool))
    (hP : GaussMarginal P) {S : Set (Vec d)} (hS : MeasurableSet S) :
    P.real (Prod.fst ⁻¹' S) = (gauss d).real S := by
  unfold Measure.real
  rw [← Measure.map_apply measurable_fst hS,hP]

theorem cg_protocol_massart_gap {d : ℕ} (P : Measure (Vec d × Bool)) [IsProbabilityMeasure P]
    (hP : GaussMarginal P) (h g : Vec d → Bool) (hh : Measurable h) (hg : Measurable g)
    {η : ℝ} (h0 : 0 ≤ η) (hM : IsMassart P h η) :
    (1-2*η) * (gauss d).real {x | h x ≠ g x} ≤ risk P g - risk P h := by
  let E : Set (Vec d) := {x | h x ≠ g x}
  have hE : MeasurableSet E := (measurableSet_eq_fun hh hg).compl
  have H := cg_protocol_massart_real P h h0 hM hE
  have R := cg_risk_disagreement_events P h g hh hg
  change risk P h - risk P g =
    2 * P.real {x | h x.1 ≠ x.2 ∧ x.1 ∈ E} - P.real (Prod.fst ⁻¹' E) at R
  rw [cg_protocol_param_disagreement_real P hP hE] at R
  change (1-2*η) * (gauss d).real E ≤ _
  linarith

theorem cg_protocol_massart_check_transfer {d : ℕ} (P : Measure (Vec d × Bool))
    [IsProbabilityMeasure P] (hP : GaussMarginal P)
    (h g : Vec d → Bool) (hh : Measurable h) (hg : Measurable g)
    {η : ℝ} (h0 : 0 ≤ η) (hM : IsMassart P h η) {T : Set (Vec d)} (hT : MeasurableSet T) :
    P.real {x | g x.1 ≠ x.2 ∧ x.1 ∈ T} ≤
       η * (gauss d).real T + (gauss d).real {x | h x ≠ g x} := by
  let E : Set (Vec d) := {x | h x ≠ g x}
  have hE : MeasurableSet E := (measurableSet_eq_fun hh hg).compl
  have H := cg_protocol_massart_real P h h0 hM hT
  have hsub : {x : Vec d × Bool | g x.1 ≠ x.2 ∧ x.1 ∈ T} ⊆
      {x | h x.1 ≠ x.2 ∧ x.1 ∈ T} ∪ (Prod.fst ⁻¹' E) := by
    rintro x ⟨hg',hx⟩
    by_cases h : h x.1 = g x.1
    · exact Or.inl ⟨h ▸ hg',hx⟩
    · exact Or.inr h
  have L := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le (μ := P) _ _)
  rw [cg_protocol_param_disagreement_real P hP hE] at L
  change _ ≤ η * (gauss d).real T + (gauss d).real E
  linarith

end CondGeoVerif
end CGSource109

-- CGWeightedMassart
section CGSource110

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix
namespace CondGeoVerif

theorem cg_protocol_weighted_massart {d : ℕ} (μ : Measure (Vec d × Bool))
    [IsProbabilityMeasure μ] (hμ : GaussMarginal μ)
    (h g : Vec d → Bool) (hh : Measurable h) (hg : Measurable g)
    {η : ℝ} (hη : 0 ≤ η) (hM : IsMassart μ h η)
    (w : Vec d → ℝ) (hw : Measurable w) (hwb : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    (∫ p, w p.1*(ind (decide (p.2 ≠ g p.1))-η) ∂μ) ≤ cgDisagreement h g := by
  let E : Set (Vec d × Bool) := {p | p.2 ≠ h p.1}
  let G : Set (Vec d × Bool) := {p | p.2 ≠ g p.1}
  let D : Set (Vec d) := {x | h x ≠ g x}
  have hE : MeasurableSet E := (measurableSet_eq_fun measurable_snd (hh.comp measurable_fst)).compl
  have hG : MeasurableSet G := (measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)).compl
  have hD : MeasurableSet D := (measurableSet_eq_fun hh hg).compl
  let a := (μ.restrict E).map (Prod.fst : Vec d × Bool → Vec d)
  let c := ENNReal.ofReal η • gauss d
  have hac : a ≤ c := by
    refine Measure.le_iff.mpr (fun S hS => ?_)
    unfold a c
    rw [Measure.map_apply measurable_fst hS,Measure.restrict_apply (hS.preimage measurable_fst),
      Measure.smul_apply]
    exact hM S hS
  have hc : IsFiniteMeasure c := by
    unfold c
    constructor
    simpa [Measure.smul_apply,measure_univ,smul_eq_mul] using (ENNReal.ofReal_lt_top (r:=η))
  have wint : Integrable w c :=
    Integrable.of_bound hw.aestronglyMeasurable 1 <| Filter.Eventually.of_forall
      (fun x => by rw [Real.norm_of_nonneg (hwb x).1]; exact (hwb x).2)
  have hwa : (∫ x,w x ∂a) ≤ ∫ x,w x ∂c :=
    integral_mono_measure hac (Filter.Eventually.of_forall (fun x => (hwb x).1)) wint
  have Hw (ν : Measure (Vec d × Bool)) [IsFiniteMeasure ν] :
      Integrable (fun p => w p.1) ν :=
    Integrable.of_bound (hw.comp measurable_fst).aestronglyMeasurable 1 <|
      Filter.Eventually.of_forall (fun p => by rw [Real.norm_of_nonneg (hwb p.1).1]; exact (hwb p.1).2)
  let W (p : Vec d × Bool) := w p.1
  have hwe : (∫ p,E.indicator W p ∂μ) ≤ η*(∫ p,W p ∂μ) := by
    rw [integral_indicator hE,← integral_map measurable_fst.aemeasurable hw.aestronglyMeasurable]
    calc
      _ ≤ ∫ x,w x ∂c := hwa
      _ = _ := by
        unfold c
        rw [integral_smul_measure,ENNReal.toReal_ofReal hη,smul_eq_mul]
        congr 1
        unfold W
        rw [← integral_map measurable_fst.aemeasurable hw.aestronglyMeasurable,
          show μ.map Prod.fst=gauss d from hμ]
  have eqG (p : Vec d × Bool) : W p*ind (decide (p.2 ≠ g p.1)) = G.indicator W p := by
    by_cases h : p.2 ≠ g p.1
    · have hG' : p ∈ G := h
      rw [Set.indicator_of_mem hG']
      simp [ind,h]
    · have hG' : p ∉ G := h
      rw [Set.indicator_of_notMem hG']
      simp [ind,h]
  have hpoint (p : Vec d × Bool) :
      W p*(ind (decide (p.2 ≠ g p.1))-η) ≤
        E.indicator W p + (Prod.fst ⁻¹' D).indicator (fun _ => (1:ℝ)) p - η*W p := by
    rw [mul_sub,eqG,mul_comm (W p) η]
    apply sub_le_sub_right
    have nonneg : 0 ≤ W p := (hwb _).1
    have le1 : W p ≤ 1 := (hwb _).2
    by_cases hD' : p.1 ∈ D
    · have hpre : p ∈ Prod.fst ⁻¹' D := hD'
      rw [Set.indicator_of_mem hpre]
      have Gbound : G.indicator W p ≤ W p := by
        by_cases hG' : p ∈ G
        · rw [Set.indicator_of_mem hG']
        · rw [Set.indicator_of_notMem hG']; exact nonneg
      have Ebound : 0 ≤ E.indicator W p := by
        by_cases hE' : p ∈ E
        · rw [Set.indicator_of_mem hE']; exact nonneg
        · rw [Set.indicator_of_notMem hE']
      linarith
    · have hpre : p ∉ Prod.fst ⁻¹' D := hD'
      rw [Set.indicator_of_notMem hpre,add_zero]
      have ee : h p.1 = g p.1 := not_ne_iff.mp hD'
      have eq : p ∈ G ↔ p ∈ E := by change (p.2 ≠ g p.1) ↔ (p.2 ≠ h p.1); rw [ee]
      by_cases hE' : p ∈ E
      · rw [Set.indicator_of_mem hE',Set.indicator_of_mem (eq.mpr hE')]
      · rw [Set.indicator_of_notMem hE',Set.indicator_of_notMem (fun h => hE' (eq.mp h))]
  have hWi : Integrable W μ := Hw μ
  have hEi := hWi.indicator hE
  have hDi := (integrable_const (1:ℝ) (μ:=μ)).indicator (hD.preimage measurable_fst)
  have hI : Integrable (fun p : Vec d × Bool =>
      W p*(ind (decide (p.2 ≠ g p.1))-η)) μ := by
    have H := (hWi.indicator hG).sub (hWi.const_mul η)
    convert H using 1
    ext p
    change W p*(ind (decide (p.2 ≠ g p.1))-η) = G.indicator W p-η*W p
    rw [mul_sub,eqG,mul_comm (W p) η]
  let I : Vec d × Bool → ℝ := (Prod.fst ⁻¹' D).indicator (fun _ => 1)
  have H : (∫ p,W p*(ind (decide (p.2 ≠ g p.1))-η) ∂μ) ≤
      ∫ p,E.indicator W p + I p - η*W p ∂μ :=
    integral_mono hI ((hEi.add hDi).sub (hWi.const_mul η)) hpoint
  have Hsplit : (∫ p,E.indicator W p + I p - η*W p ∂μ) =
      (∫ p,E.indicator W p + I p ∂μ) - ∫ p, η*W p ∂μ :=
    integral_sub (hEi.add hDi) (hWi.const_mul η)
  have Hplus : (∫ p,E.indicator W p + I p ∂μ) =
      (∫ p,E.indicator W p ∂μ) + ∫ p,I p ∂μ :=
    integral_add hEi hDi
  rw [Hsplit,Hplus,integral_const_mul] at H
  unfold I at H
  rw [integral_indicator (hD.preimage measurable_fst),setIntegral_const,smul_eq_mul,mul_one] at H
  have hMap : μ.real (Prod.fst ⁻¹' D) = (gauss d).real D :=
    cg_protocol_param_disagreement_real μ hμ hD
  change _ ≤ _ + μ.real (Prod.fst ⁻¹' D) - _ at H
  rw [hMap] at H
  unfold cgDisagreement
  exact H.trans (by linarith only [hwe])

theorem cg_protocol_honest_scalar_probe {d m k : ℕ} (μ : Measure (Vec d × Bool))
    [IsProbabilityMeasure μ] (hμ : GaussMarginal μ)
    (h : Vec d → Bool) (hh : Measurable h)
    (f : Vec k → Bool) (hf : Measurable f)
    (P : Matrix (Fin d) (Fin m) ℝ) (α : Vec m → ℝ)
    (hα : Measurable α) (hαb : ∀ u, 0 ≤ α u ∧ α u ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (hM : IsMassart μ h η) :
    scalarStat μ η f P α ≤ cgDisagreement h (frameRule f (P*coordFrame m k)) := by
  let g := frameRule f (P*coordFrame m k)
  let w : Vec d → ℝ := α ∘ revealed P
  have hw : Measurable w := hα.comp (cg_matVec_continuous Pᵀ).measurable
  have hg : Measurable g := hf.comp (cg_matVec_continuous (P*coordFrame m k)ᵀ).measurable
  have H := cg_protocol_weighted_massart μ hμ h g hh hg hη hM w hw (fun x => hαb _)
  convert H using 1
  unfold scalarStat
  apply integral_congr_ae
  filter_upwards [] with p
  rw [cg_protocol_err_as_base]
  simp [w,g,ne_comm]

end CondGeoVerif

end CGSource110

-- CGFiniteLiftSound
section CGSource111

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped Matrix
namespace CondGeoVerif

set_option maxHeartbeats 1300000 in
theorem cg_protocol_finite_probe_risk {d m k : ℕ} (hK : 1 ≤ k)
    (hkm : k ≤ m) (hmd : m ≤ d) {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2)
    (F : Set (Vec k → Bool)) (hF : ∀ g ∈ F,Measurable g)
    (F₀ : Finset (Vec k → Bool)) (hsub : (↑F₀ : Set _) ⊆ F)
    (f : Vec k → Bool) (hf : f ∈ F₀)
    (hJ : ∀ g ∈ F₀,∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A → Jprog 1 f g A η ≤ 0)
    (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m)
    (a b ρ σ : ℝ)
    (hcov : ∀ g ∈ F,∃ g' ∈ F₀,cgDisagreement g g' ≤ ρ)
    (r : ℕ) (hr : r = min k (d-m))
    (T : Finset (Matrix (Fin (m+r)) (Fin k) ℝ))
    (hT : (↑T : Set _) ⊆ stiefel (m+r) k)
    (hprobe : ∀ g ∈ F₀, ∀ W ∈ stiefel d k,
      ∃ (Z : Matrix (Fin (m+r)) (Fin k) ℝ), Z ∈ T ∧
        ∃ N : Matrix (Fin d) (Fin r) ℝ, N ∈ stiefel d r ∧ Pᵀ*N=0 ∧
          cgDisagreement (frameRule g W) (frameRule g
            (P*cgTopRows (m:=m) (r:=r) Z + N*cgBottomRows (m:=m) (r:=r) Z)) ≤ σ)
    (dual : (g : F₀) → (Z : T) →
      CGProbeDual f g.val η (cgTopRows (m:=m) (r:=r) Z.val) (cgBottomRows (m:=m) (r:=r) Z.val))
    (μ : ProbabilityMeasure (Vec d × Bool)) (hμ : GaussMarginal (μ : Measure (Vec d × Bool)))
    (ha : ∀ g Z, scalarStat (μ : Measure (Vec d × Bool)) η f P (dual g Z).α ≤ a)
    (hb : ∀ g Z, frob (vecStat (μ : Measure (Vec d × Bool)) f P (dual g Z).γ) ≤ b) :
    risk (μ : Measure (Vec d × Bool)) (frameRule f (P*coordFrame m k)) ≤
      opt (μ : Measure (Vec d × Bool)) (projClass F d) + (2*a+2*Real.sqrt k*b+ρ+σ) := by
  subst r
  let r := min k (d-m)
  let label := (μ : Measure (Vec d × Bool))
  let C := 2*a+2*Real.sqrt k*b+ρ+σ
  let c := frameRule f (P*coordFrame m k)
  have p0 : c ∈ projClass F d :=
    ⟨f,hsub hf,P*coordFrame m k,
      cg_protocol_stiefel_mul P (coordFrame m k) hP (cg_corr_coord_stiefel hkm),rfl⟩
  letI : Nonempty (projClass F d) := ⟨⟨c,p0⟩⟩
  change risk label c ≤ opt label (projClass F d) + C
  have H : risk label c-C ≤ opt label (projClass F d) := by
    unfold opt
    apply le_ciInf
    intro w
    obtain ⟨g,hg,W,hW,hw⟩ := w.property
    obtain ⟨g',hg',hgg'⟩ := hcov g hg
    obtain ⟨Z,hZ,N,hN,hPN,hnear⟩ := hprobe g' hg' W hW
    let gd : F₀ := ⟨g',hg'⟩
    let Zd : T := ⟨Z,hZ⟩
    let D := dual gd Zd
    let X := cgTopRows (m:=m) (r:=r) Z
    let Y := cgBottomRows (m:=m) (r:=r) Z
    have hg0 : Measurable g' := hF _ (hsub hg')
    have hXY : Xᵀ*X+Yᵀ*Y=1 := by
      have HS := cg_protocol_stack_gram X Y
      rw [cg_protocol_stack_top_bottom] at HS
      exact HS.symm.trans (hT hZ)
    have Hlift := cg_protocol_checked_cross_rule_lift hK hkm hmd h0 h1 f g' (hF _ (hsub hf)) hg0 (hJ g' hg')
      P hP X Y hXY D.α D.γ D.hα D.hγ D.hmin μ hμ N hN hPN
    have hh := cg_projected_rule_disagreement g g' (hF _ hg) hg0 hW
    let t := frameRule g' (P*X+N*Y)
    have hdis : cgDisagreement (frameRule g W) t ≤ ρ+σ :=
      (cg_disagreement_triangle _ (frameRule g' W) _).trans
        (add_le_add (hh.trans_le hgg') hnear)
    have hd := cg_risk_abs_le_disagreement label hμ
      (hg0.comp (cg_matVec_continuous (P*X+N*Y)ᵀ).measurable)
      ((hF g hg).comp (cg_matVec_continuous Wᵀ).measurable)
    have eq : cgDisagreement t (frameRule g W) = cgDisagreement (frameRule g W) t := by
      unfold cgDisagreement
      congr 1
      ext x
      exact ne_comm
    have Hr : risk label t ≤ risk label (frameRule g W)+ρ+σ := by
      have Hd := (le_abs_self _).trans hd
      change risk label t-risk label (frameRule g W) ≤ cgDisagreement t (frameRule g W) at Hd
      rw [eq] at Hd
      linarith only [Hd,hdis]
    have Hb := mul_le_mul_of_nonneg_left (hb gd Zd) (by positivity : 0 ≤ 2*Real.sqrt k)
    have Ha := ha gd Zd
    change risk label c - risk label t ≤
      2 * scalarStat label η f P D.α+2*Real.sqrt k*frob (vecStat label f P D.γ) at Hlift
    change risk label c-C ≤ risk label w.val
    rw [hw]
    unfold C
    linarith only [Hlift,Hr,Ha,Hb]
  linarith

end CondGeoVerif
end CGSource111

-- CGSquareRootFrameScreen
section CGSource112

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif
set_option maxHeartbeats 2500000

section

variable {d m k n l : ℕ} {F₀ : Finset (Vec k→Bool)}
variable (T : Finset (CGCoefficientMatrix k d m))
variable (f : F₀)
variable (hf : ∀ g∈F₀,Measurable g)
variable {η : ℝ} (hη0 : 0< η) (hη1 : η< 1/2)
variable (a t : ℝ)

noncomputable def cgPairProbeDual (g : F₀) (Z : T) :
    CGProbeDual f.val g.val η (cgTopRows (m:=m) (r:=CGResidualRank k d m) Z.val)
      (cgBottomRows (m:=m) (r:=CGResidualRank k d m) Z.val) :=
  cg_protocol_probe_dual (hf _ f.property) (hf _ g.property) hη0 hη1 _ _

noncomputable def cgScreenDual (i : Fin (F₀.card*T.card)) :=
  cgPairProbeDual (d:=d) (m:=m) T f hf hη0 hη1 (cgProbeIxEquiv (d:=d) (m:=m) F₀ T i).1 (cgProbeIxEquiv (d:=d) (m:=m) F₀ T i).2

noncomputable def cgSquareRootFrameScreen (P : Matrix (Fin d) (Fin m) ℝ)
    (s : CGFitSample d (l*n)) : Bool :=
  cgGenericFrameScreen (I:=Fin (F₀.card*T.card)) (n:=n) (l:=l) f.val
    (fun i => (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).α)
    (fun i => (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).γ) η a t P s

theorem cg_protocol_square_root_frame_screen_joint {Ω : Type*} [MeasurableSpace Ω]
    (P : Ω→Matrix (Fin d) (Fin m) ℝ) (hP : ∀ i j,Measurable (fun ω => P ω i j)) :
    Measurable (fun w : Ω × CGFitSample d (l*n) =>
      cgSquareRootFrameScreen (d:=d) (m:=m) (n:=n) (l:=l) T f hf hη0 hη1 a t (P w.1) w.2) := by
  exact cg_protocol_generic_frame_screen_joint (I:=Fin (F₀.card*T.card)) (n:=n) (l:=l)
    f.val (hf _ f.property)
    (fun i => (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).α)
    (fun i => (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).hα)
    (fun i => (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).γ)
    (fun i => (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).hγ) η a t P hP

theorem cg_protocol_square_root_frame_screen_measurable
    (P : Matrix (Fin d) (Fin m) ℝ) :
    Measurable (cgSquareRootFrameScreen (d:=d) (m:=m) (n:=n) (l:=l) T f hf hη0 hη1 a t P) := by
  let H (w : Unit × CGFitSample d (l*n)) :=
    cgSquareRootFrameScreen (d:=d) (m:=m) (n:=n) (l:=l) T f hf hη0 hη1 a t P w.2
  have hH : Measurable H := cg_protocol_square_root_frame_screen_joint
    (Ω:=Unit) (d:=d) (m:=m) (n:=n) (l:=l) T f hf hη0 hη1 a t (fun _ => P) (fun _ _ => measurable_const)
  have E : cgSquareRootFrameScreen (d:=d) (m:=m) (n:=n) (l:=l) T f hf hη0 hη1 a t P =
      (fun x => H ((),x)) := rfl
  rw [E]
  exact cg_protocol_unit_section H hH

set_option maxHeartbeats 2500000 in
theorem cg_protocol_square_root_frame_screen_wrong
    (P : Matrix (Fin d) (Fin m) ℝ) (hP : P ∈ stiefel d m)
    (μ : ProbabilityMeasure (Vec d × Bool)) (hμ : GaussMarginal (μ : Measure (Vec d × Bool)))
    (ha : 0< a) (ht : 0< t) (hn : 2≤ n) (hl : 0< l)
    (hnS : Real.exp (-(n:ℝ)*(a/4)^2/2)≤ 1/16)
    (hnV : 512*4^2*Real.sqrt ((d*CGResidualRank k d m:ℕ):ℝ)/t^2 ≤ n) :
    let A (i : Fin (F₀.card*T.card)) :=
      scalarStat (μ : Measure (Vec d × Bool)) η f.val P (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).α
    let V (i : Fin (F₀.card*T.card)) :=
      frob (vecStat (μ : Measure (Vec d × Bool)) f.val P (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).γ)
    let pass := cgSquareRootFrameScreen (d:=d) (m:=m) (n:=n) (l:=l) T f hf hη0 hη1 a t P
    ((∀ i,A i≤ a/2 ∧ V i≤ t/4) →
       sampleLaw μ (l*n) {s | pass s=false}≤
        ENNReal.ofReal (((F₀.card*T.card:ℕ):ℝ)*Real.exp (-(9/32)*(l:ℝ)))) ∧
    ((∃ i,a< A i ∨ t< V i) →
       sampleLaw μ (l*n) {s | pass s=true}≤ ENNReal.ofReal (Real.exp (-(9/32)*(l:ℝ)))) := by
  let α (i : Fin (F₀.card*T.card)) := (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).α
  let γ (i : Fin (F₀.card*T.card)) := (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).γ
  have H := cg_protocol_generic_frame_screen_wrong (I:=Fin (F₀.card*T.card)) f.val (hf _ f.property)
    α (fun i => (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).hα)
    γ (fun i => (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).hγ)
    (fun i => (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).hαBound)
    (fun i => (cgScreenDual (d:=d) (m:=m) T f hf hη0 hη1 i).hγBound)
    η a t ⟨hη0.le,by linarith⟩ P hP μ hμ ha ht hn hl hnS hnV
  simpa only [Fintype.card_fin,cgSquareRootFrameScreen,α,γ] using H

end

end CondGeoVerif
end CGSource112

-- CGHistoryFlatSample
section CGSource113

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CondGeoVerif

def cgHistorySize (m n : ℕ) : ℕ → ℕ
  | 0 => m
  | t+1 => cgHistorySize m n t+n

theorem cg_protocol_history_size (m n t : ℕ) : cgHistorySize m n t=m+n*t := by
  induction t with
  | zero => simp [cgHistorySize]
  | succ t ih => simp [cgHistorySize,ih,Nat.mul_succ,Nat.add_assoc]

abbrev cgSamplePair {X : Type} [MeasurableSpace X] (m n : ℕ) :
    (Fin (m+n) → X) → (Fin m → X) × (Fin n → X) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => X)) ∘
    (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => X) finSumFinEquiv.symm)

def cgSplitHistorySample {X : Type} [MeasurableSpace X] (m n : ℕ) :
    (t : ℕ) → (Fin (cgHistorySize m n t) → X) → cgHistory (Fin m → X) (Fin n → X) t
  | 0 => id
  | t+1 => Prod.map (cgSplitHistorySample m n t) id ∘ cgSamplePair (cgHistorySize m n t) n

theorem cg_protocol_split_history_sample {X : Type} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (m n t : ℕ) :
    MeasurePreserving (cgSplitHistorySample (X:=X) m n t)
      (Measure.pi (fun _ : Fin (cgHistorySize m n t) => P))
      (cgHistoryLaw (Measure.pi (fun _ : Fin m => P)) (Measure.pi (fun _ : Fin n => P)) t) := by
  induction t with
  | zero => exact MeasurePreserving.id _
  | succ t ih =>
    let M := Measure.pi (fun _ : Fin (cgHistorySize m n t) => P)
    let N := Measure.pi (fun _ : Fin n => P)
    let R := cgHistoryLaw (Measure.pi (fun _ : Fin m => P)) N t
    let H := cgSplitHistorySample (X:=X) m n t
    have H₁ : MeasurePreserving (cgSamplePair (X:=X) (cgHistorySize m n t) n)
        (Measure.pi (fun _ : Fin (cgHistorySize m n (t+1)) => P)) (M.prod N) :=
      cg_protocol_split_samples P (cgHistorySize m n t) n
    have H₂ : MeasurePreserving (Prod.map H id) (M.prod N) (R.prod N) := by
      refine ⟨ih.measurable.prodMap measurable_id,?_⟩
      rw [← Measure.map_prod_map M N ih.measurable measurable_id,ih.map_eq,Measure.map_id]
    exact H₂.comp H₁

end CondGeoVerif
end CGSource113

-- CGHonestBookRoute
section CGSource114

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

section

variable {Ω : Type} [MeasurableSpace Ω] {k d N T n : ℕ} {F₀ : Finset (Vec k→Bool)}
variable (hf : ∀ g∈F₀,Measurable g) {σ D η : ℝ} (K : CGProbeBook F₀ d N σ D)
variable (hη0 : 0< η) (hη1 : η< 1/2) (f : F₀)
variable (F : CGMeasFrame Ω d k)

abbrev cgBookAt (j : ℕ) := (K.cover (k+j) (Nat.le_add_right k j)).T
abbrev cgBookIx (j : ℕ) := Fin (F₀.card*(cgBookAt K j).card)

noncomputable def cgBookFitGamma (j : ℕ) (i : cgBookIx K j) :
    Vec (k+j) → Vec (cgFitRank k d j) :=
  (cgScreenDual (d:=d) (m:=k+j) (cgBookAt K j) f hf hη0 hη1 i).γ

set_option maxHeartbeats 1500000 in
theorem cg_protocol_honest_book_route (hk : 1≤ k) (hT : k+T≤ d) (hN : k+T≤ N)
    (z ξ : ℝ) (hz : 0< z) (hξ : 0< ξ)
    (hrate : ∀ j< T, ξ ≤ z/Real.sqrt (cgFitRank k d j)-ξ)
    (hcap : k+T=d ∨ 16<(T:ℝ)*ξ^2)
    (β : ℝ≥0∞)
    (hbudget : ∀ j< T, ENNReal.ofReal (D*(2*5^(d*cgFitRank k d j)*
      Real.exp (-((n:ℝ)*ξ^2)/(64*4^2))))≤ β) :
    ∃ (pick : cgFitHistory Ω d n T → Fin (T+1))
      (P : (j : Fin (T+1)) → cgFitHistory Ω d n T → Matrix (Fin d) (Fin (k+j.val)) ℝ),
      Measurable pick ∧ (∀ j a b, Measurable (fun ω => P j ω a b)) ∧
      (∀ j w,P j w∈stiefel d (k+j.val)) ∧
      (∀ j w,P j w * coordFrame (k+j.val) k =
        F.P (cgHistoryPrefix (Nat.zero_le T) w) * coordFrame k k) ∧
      ∀ (M : Measure Ω) [IsProbabilityMeasure M]
        (μ : ProbabilityMeasure (Vec d × Bool)), GaussMarginal (μ : Measure (Vec d × Bool)) →
        ∃ Good : Set (cgFitHistory Ω d n T), MeasurableSet Good ∧
          cgHistoryLaw M (sampleLaw μ n) T Goodᶜ≤(T:ℝ≥0∞)*β ∧
          ∀ w∈Good, ∀ i : cgBookIx K (pick w).val,
            frob (vecStat (μ : Measure (Vec d × Bool)) f.val (P (pick w) w)
              (cgBookFitGamma hf K hη0 hη1 f (pick w).val i))≤ z+ξ := by
  let G := cgBookFitGamma hf K hη0 hη1 f
  have hG j i : Measurable (G j i) := (cgScreenDual (d:=d) (m:=k+j) (cgBookAt K j) f hf hη0 hη1 i).hγ
  haveI : ∀ j,Nonempty (cgBookIx K j) := by
    intro j
    have hu : 0< F₀.card := (show F₀.Nonempty from ⟨f.val,f.property⟩).card_pos
    have hv : 0<(cgBookAt K j).card := (K.cover (k+j) (Nat.le_add_right k j)).ne.card_pos
    exact ⟨⟨0,Nat.mul_pos hu hv⟩⟩
  let J := cgBookIx K
  obtain ⟨pick,hpick,hpass⟩ := cg_protocol_honest_fit_output (n:=n) J G hG F f.val
    (hf _ f.property) z hz hk hT
  let P (j : Fin (T+1)) (w : cgFitHistory Ω d n T) :=
    cgFramePathAt J G hG F f.val (hf _ f.property) z hz hk hT w j.val (by have := j.isLt; omega)
  have bound4 j i u : ‖G j i u‖ ≤ 4 := (cgScreenDual (d:=d) (m:=k+j) (cgBookAt K j) f hf hη0 hη1 i).hγBound u
  refine ⟨pick,P,hpick,?_,?_,?_,?_⟩
  · intro j a b
    have hj : j.val≤ T := by have := j.isLt; omega
    exact ((cgHonestFitPath (n:=n) J G hG F f.val (hf _ f.property) z hz hk hT j.val hj).measurable_entry a b).comp
      (cg_protocol_history_prefix_measurable hj)
  · intro j w
    have hj : j.val≤ T := by have := j.isLt; omega
    exact (cgHonestFitPath (n:=n) J G hG F f.val (hf _ f.property) z hz hk hT j.val hj).valid _
  · intro j w
    exact cg_protocol_fit_path_anchor J G hG F f.val (hf _ f.property) z hz hk hT w j.val _
  · intro M _ μ hμ
    have hb (j : ℕ) (hj : j< T) :
        ENNReal.ofReal ((Fintype.card (J j):ℝ)*(2*5^(d*cgFitRank k d j)*
          Real.exp (-((n:ℝ)*ξ^2)/(64*4^2))))≤ β := by
      have count := K.count (k+j) (Nat.le_add_right k j) (by omega)
      have Ec : (Fintype.card (J j):ℝ)=((F₀.card*(cgBookAt K j).card:ℕ):ℝ) := by
        change (Fintype.card (Fin (F₀.card*(cgBookAt K j).card)):ℝ)=_
        rw [Fintype.card_fin]
      rw [Ec]
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right count (by positivity))).trans
        (hbudget j hj)
    obtain ⟨Good,hGood,hprob,H⟩ := cg_protocol_honest_fit_path_probability
      J G hG F f.val (hf _ f.property) z hz hk hT M μ hμ
      (∅ : Set Ω) MeasurableSet.empty 0 β (by simp) 4 ξ (by norm_num) hξ bound4 hb
    refine ⟨Good,hGood,by simpa only [zero_add] using hprob,fun w hw => ?_⟩
    exact hpass μ hμ 4 ξ (by norm_num) hξ bound4 hrate
      (by simpa only [show (4:ℝ)^2=16 by norm_num] using hcap) w (H w hw).2

end
end CondGeoVerif
end CGSource114

-- CGUniformHoeffding
section CGSource115

open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Uniform two-sided concentration for bounded observations when the
observations are independent for each tested candidate. -/
theorem cg_uniform_mean_tail {I : Type*} (H : Finset I) {n : ℕ} (hn : 0 < n)
    (X : I → Fin n → Ω → ℝ)
    (hX : ∀ a ∈ H, iIndepFun (X a) μ)
    (hm : ∀ a ∈ H, ∀ i, Measurable (X a i))
    (hb : ∀ a ∈ H, ∀ i ω, X a i ω ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∃ a ∈ H,
      t < |(∑ i, (X a i ω - ∫ z, X a i z ∂μ)) / (n : ℝ)|} ≤
      (H.card : ℝ) * (2 * Real.exp (-(2 * (n : ℝ) * t^2))) := by
  let Z (a : I) (i : Fin n) (ω : Ω) : ℝ := X a i ω - ∫ z, X a i z ∂μ
  let U (a : I) : Set Ω := {ω | (n : ℝ) * t ≤ ∑ i, Z a i ω}
  let L (a : I) : Set Ω := {ω | (n : ℝ) * t ≤ ∑ i, -Z a i ω}
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htN : 0 ≤ (n : ℝ) * t := by positivity
  have hcalc : Real.exp (-((n : ℝ) * t)^2 /
      (2 * ∑ _ : Fin n, ((1 / 4 : ℝ≥0) : ℝ))) = Real.exp (-(2 * (n : ℝ) * t^2)) := by
    congr 1
    simp
    field_simp
    <;> ring
  have hU (a : I) (ha : a ∈ H) : μ.real (U a) ≤ Real.exp (-(2 * (n : ℝ) * t^2)) := by
    have hind : iIndepFun (Z a) μ := (hX a ha).comp
      (fun i z => z - ∫ w, X a i w ∂μ) (fun _ => measurable_id.sub_const _)
    have hsub (i : Fin n) : HasSubgaussianMGF (Z a i) (1/4) μ := by
      have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (hm a ha i).aemeasurable
        (Filter.Eventually.of_forall (hb a ha i))
      convert h using 1 <;> norm_num
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
      (s := Finset.univ) (c := fun _ => (1/4 : ℝ≥0)) (fun i _ => hsub i) htN
    change μ.real (U a) ≤ _ at h
    convert h using 1 <;> simpa using hcalc.symm
  have hL (a : I) (ha : a ∈ H) : μ.real (L a) ≤ Real.exp (-(2 * (n : ℝ) * t^2)) := by
    have hind : iIndepFun (fun i ω => -Z a i ω) μ := ((hX a ha).comp
      (fun i z => z - ∫ w, X a i w ∂μ) (fun _ => measurable_id.sub_const _)).comp
      (fun (_ : Fin n) (z : ℝ) => -z) (fun _ => measurable_neg)
    have hsub (i : Fin n) : HasSubgaussianMGF (Z a i) (1/4) μ := by
      have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (hm a ha i).aemeasurable
        (Filter.Eventually.of_forall (hb a ha i))
      convert h using 1 <;> norm_num
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
      (s := Finset.univ) (c := fun _ => (1/4 : ℝ≥0)) (fun i _ => (hsub i).neg) htN
    change μ.real (L a) ≤ _ at h
    convert h using 1 <;> simpa using hcalc.symm
  have hset : {ω | ∃ a ∈ H, t < |(∑ i, Z a i ω) / (n : ℝ)|} ⊆
      ⋃ a ∈ H, U a ∪ L a := by
    rintro ω ⟨a, ha, hω⟩
    refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, ?_⟩⟩
    rw [abs_div, abs_of_nonneg hnR.le] at hω
    have hh := (lt_div_iff₀ hnR).mp hω
    by_cases hz : 0 ≤ ∑ i, Z a i ω
    · exact Or.inl (by rw [abs_of_nonneg hz, mul_comm] at hh; exact hh.le)
    · apply Or.inr
      change (n : ℝ) * t ≤ ∑ i, -Z a i ω
      rw [Finset.sum_neg_distrib]
      rw [abs_of_nonpos (le_of_not_ge hz), mul_comm] at hh
      exact hh.le
  change μ.real {ω | ∃ a ∈ H, t < |(∑ i, Z a i ω) / (n : ℝ)|} ≤ _
  refine (measureReal_mono hset (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le H _).trans ?_)
  calc
    _ ≤ ∑ a ∈ H, (2 * Real.exp (-(2 * (n : ℝ) * t^2))) :=
      Finset.sum_le_sum (fun a ha =>
        (measureReal_union_le _ _).trans (by linarith only [hU a ha, hL a ha]))
    _ = _ := by simp

end

end CGSource115

-- CGConstantConcentration
section CGSource116

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_protocol_batch_concentration {X I : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (T : Finset I) (score : I → X → ℝ)
    (hm : ∀ i ∈ T, Measurable (score i)) (hb : ∀ i ∈ T, ∀ x, score i x ∈ Icc (0:ℝ) 1)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    (Measure.pi (fun _ : Fin n => P)).real {s | ∃ i ∈ T, t <
      |cg_holdoutMean (score i) s - ∫ x, score i x ∂P|} ≤
      (T.card : ℝ) * (2 * Real.exp (-(2 * (n : ℝ) * t^2))) := by
  let Q := Measure.pi (fun _ : Fin n => P)
  let Y (i : I) (j : Fin n) (x : Fin n → X) := score i (x j)
  have hy : ∀ i ∈ T, iIndepFun (Y i) Q := by
    intro i hi
    exact iIndepFun_pi (fun _ => (hm i hi).aemeasurable)
  have hmy : ∀ i ∈ T, ∀ j, Measurable (Y i j) :=
    fun i hi j => (hm i hi).comp (measurable_pi_apply j)
  have imy (i : I) (hi : i ∈ T) (j : Fin n) : (∫ x, Y i j x ∂Q) = ∫ x, score i x ∂P := by
    have H := measurePreserving_eval (fun _ : Fin n => P) j
    rw [show (∫ x, Y i j x ∂Q) = ∫ x, score i ((fun z : Fin n → X => z j) x) ∂Q from rfl,
      ← integral_map (f := score i) H.measurable.aemeasurable
        (by rw [H.map_eq]; exact (hm i hi).aestronglyMeasurable),H.map_eq]
  have A := cg_uniform_mean_tail T hn Y hy hmy (fun i hi j x => hb i hi (x j)) ht
  apply (measureReal_mono (μ := Q) ?_).trans A
  rintro s ⟨i,hi,hs⟩
  refine ⟨i,hi,?_⟩
  simp_rw [imy i hi,Y,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sub_div, mul_div_cancel_left₀ _ hnR]
  exact hs

end CondGeoVerif
end CGSource116

-- CGConstantRouter
section CGSource117

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_protocol_joint_sections {U Y I : Type*} [MeasurableSpace U] [MeasurableSpace Y]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    (route : U → I) (hroute : Measurable route) (B : I → Set Y) (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet {p : U × Y | p.2 ∈ B (route p.1)} := by
  have E : {p : U × Y | p.2 ∈ B (route p.1)} =
      ⋃ i, (route ⁻¹' ({i} : Set I)) ×ˢ B i := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion,mem_prod,mem_preimage,mem_singleton_iff]
    exact ⟨fun h => ⟨route x.1,rfl,h⟩,fun ⟨i,hi,h⟩ => hi.symm ▸ h⟩
  rw [E]
  exact MeasurableSet.iUnion (fun i => (hroute (measurableSet_singleton i)).prod (hB i))

theorem cg_protocol_route_failure {U Y I : Type*} [MeasurableSpace U] [MeasurableSpace Y]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    (M : Measure U) (P : Measure Y) [IsProbabilityMeasure M] [IsProbabilityMeasure P]
    (route : U → I) (hroute : Measurable route) (B : I → Set Y) (hB : ∀ i, MeasurableSet (B i))
    (Bad : Set U) (α β : ℝ≥0∞) (ha : M Bad ≤ α) (hb : ∀ i, P (B i) ≤ β) :
    (M.prod P) {p | p.1 ∈ Bad ∨ p.2 ∈ B (route p.1)} ≤ α + β := by
  let S : Set (U × Y) := {p | p.2 ∈ B (route p.1)}
  have hS : MeasurableSet S := cg_protocol_joint_sections route hroute B hB
  have HS : (M.prod P) S ≤ β := cg_protocol_sections_upper M P hS β (fun u => hb (route u))
  have HE : {p : U × Y | p.1 ∈ Bad ∨ p.2 ∈ B (route p.1)} = (Bad ×ˢ univ) ∪ S := by
    ext p
    simp [S]
  rw [HE]
  refine (measure_union_le _ _).trans (add_le_add ?_ HS)
  rw [Measure.prod_prod,measure_univ,mul_one]
  exact ha

noncomputable def cg_screenPass {X I : Type*} {n : ℕ} (T : Finset I) (score : I → X → ℝ)
    (level : ℝ) (s : Fin n → X) : Bool :=
  @decide (∀ i ∈ T, cg_holdoutMean (score i) s ≤ level) (Classical.propDecidable _)

theorem cg_screenPass_measurable {X I : Type*} [MeasurableSpace X] {n : ℕ}
    (T : Finset I) (score : I → X → ℝ) (hm : ∀ i ∈ T, Measurable (score i)) (level : ℝ) :
    Measurable (cg_screenPass (n := n) T score level) := by
  classical
  have H : MeasurableSet {s : Fin n → X | ∀ i ∈ T, cg_holdoutMean (score i) s ≤ level} := by
    have Hset : {s : Fin n → X | ∀ i ∈ T, cg_holdoutMean (score i) s ≤ level} =
        ⋂ i ∈ T, {s | cg_holdoutMean (score i) s ≤ level} := by ext s; simp
    rw [Hset]
    exact T.finite_toSet.measurableSet_biInter (fun i hi =>
      measurableSet_le ((Finset.measurable_sum _ fun z _ =>
        (hm i hi).comp (measurable_pi_apply z)).div_const _) measurable_const)
  have H' : Measurable (fun s : Fin n → X =>
      if s ∈ {s : Fin n → X | ∀ i ∈ T, cg_holdoutMean (score i) s ≤ level} then true else false) :=
    Measurable.ite H measurable_const measurable_const
  convert H' using 1
  ext s
  by_cases h : ∀ i ∈ T, cg_holdoutMean (score i) s ≤ level <;> simp [cg_screenPass,h]

noncomputable def cg_screenVerifier {d : ℕ} {Msg : Type} (n : ℕ)
    (h : Msg → Vec d → Bool) (hh : ∀ m, Measurable (h m))
    (A : Msg → (Fin n → Vec d × Bool) → Bool) (hA : ∀ m, Measurable (A m)) :
    OneMsgVerifier d Msg where
  m := n
  Ω := Unit
  coins := ⟨Measure.dirac (),by infer_instance⟩
  decide m s _ := if A m s = true then some (h m) else none
  accept_meas m := by
    have H : Measurable (fun p : (Fin n → Vec d × Bool) × Unit => A m p.1) :=
      (hA m).comp measurable_fst
    convert H using 1
    ext p
    cases A m p.1 <;> rfl
  pred_meas m := by
    have H : MeasurableSet {p : ((Fin n → Vec d × Bool) × Unit) × Vec d | A m p.1.1 = true} :=
      ((hA m).comp (measurable_fst.comp measurable_fst)) (measurableSet_singleton true)
    have H' : Measurable (fun p : ((Fin n → Vec d × Bool) × Unit) × Vec d =>
        if A m p.1.1 = true then h m p.2 else false) :=
      Measurable.ite H ((hh m).comp measurable_snd) measurable_const
    convert H' using 1
    ext p
    by_cases h : A m p.1.1 = true <;> simp [h]

noncomputable def cg_screenHonest {d : ℕ} {Msg : Type} (n : ℕ)
    (route : (Fin n → Vec d × Bool) → Msg) : HonestProver d Msg where
  mP := n
  Ω := Unit
  coins := ⟨Measure.dirac (),by infer_instance⟩
  send s _ := route s

end CondGeoVerif
end CGSource117

-- CGConstantNative
section CGSource118

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_protocol_screen_sound {d n : ℕ} {Msg : Type}
    (h : Msg → Vec d → Bool) (hh : ∀ m, Measurable (h m))
    (A : Msg → (Fin n → Vec d × Bool) → Bool) (hA : ∀ m, Measurable (A m))
    (H : Set (Vec d → Bool)) {ε δ : ℝ}
    (B : ProbabilityMeasure (Vec d × Bool) → Msg → Set (Fin n → Vec d × Bool))
    (hBnd : ∀ P : ProbabilityMeasure (Vec d × Bool), GaussMarginal (P : Measure (Vec d × Bool)) → ∀ m,
      sampleLaw P n (B P m) ≤ ENNReal.ofReal δ)
    (hOK : ∀ P : ProbabilityMeasure (Vec d × Bool), GaussMarginal (P : Measure (Vec d × Bool)) → ∀ m s,
      s ∉ B P m → A m s = true →
      risk (P : Measure (Vec d × Bool)) (h m) ≤ opt (P : Measure (Vec d × Bool)) H + ε) :
    OMSound (cg_screenVerifier n h hh A hA) H ε δ := by
  intro P hP m
  let V := cg_screenVerifier n h hh A hA
  apply (measure_mono (t := (B P m) ×ˢ (univ : Set Unit)) ?_).trans
  · change ((sampleLaw P n).prod (Measure.dirac ())) ((B P m) ×ˢ univ) ≤ _
    rw [Measure.prod_prod,measure_univ,mul_one]
    exact hBnd P hP m
  rintro ⟨s,_⟩ ⟨g,hd,hr⟩
  refine ⟨?_,mem_univ _⟩
  by_contra hb
  by_cases ha : A m s = true
  · have hg : h m = g := by simpa [cg_screenVerifier,ha] using hd
    exact (not_lt_of_ge (hOK P hP m s hb ha)) (hg.symm ▸ hr)
  · simp [cg_screenVerifier,ha] at hd

set_option maxHeartbeats 850000 in
theorem cg_protocol_screen_complete {d n p : ℕ} {Msg : Type}
    [MeasurableSpace Msg] [MeasurableSingletonClass Msg] [Countable Msg]
    (h : Msg → Vec d → Bool) (hh : ∀ m, Measurable (h m))
    (A : Msg → (Fin n → Vec d × Bool) → Bool) (hA : ∀ m, Measurable (A m))
    (route : (Fin p → Vec d × Bool) → Msg) (hr : Measurable route)
    (H : Set (Vec d → Bool)) {η ε δ : ℝ}
    (α β : ℝ≥0∞) (hbudget : α + β ≤ ENNReal.ofReal δ)
    (B : ProbabilityMeasure (Vec d × Bool) → Msg → Set (Fin n → Vec d × Bool))
    (Bad : ProbabilityMeasure (Vec d × Bool) → (Vec d → Bool) → Set (Fin p → Vec d × Bool))
    (hBm : ∀ P m, MeasurableSet (B P m))
    (hBb : ∀ P m, sampleLaw P n (B P m) ≤ β)
    (hBad : ∀ P : ProbabilityMeasure (Vec d × Bool), GaussMarginal (P : Measure (Vec d × Bool)) →
      ∀ g ∈ H, IsMassart (P : Measure (Vec d × Bool)) g η → sampleLaw P p (Bad P g) ≤ α)
    (hGood : ∀ P : ProbabilityMeasure (Vec d × Bool), GaussMarginal (P : Measure (Vec d × Bool)) →
      ∀ g ∈ H, IsMassart (P : Measure (Vec d × Bool)) g η → ∀ s w,
        s ∉ Bad P g → w ∉ B P (route s) →
        A (route s) w = true ∧ risk (P : Measure (Vec d × Bool)) (h (route s)) ≤
          opt (P : Measure (Vec d × Bool)) H + ε) :
    OMMassartComplete (cg_screenVerifier n h hh A hA) (cg_screenHonest p route) H η ε δ := by
  let V := cg_screenVerifier n h hh A hA
  let Hon := cg_screenHonest p route
  let U := (Fin p → Vec d × Bool) × Unit
  let W := (Fin n → Vec d × Bool) × Unit
  let r (u : U) := route u.1
  have hr' : Measurable r := hr.comp measurable_fst
  have hacc : Measurable (fun x : U × W => A (r x.1) x.2.1) := by
    have Hm : Measurable (fun p : Msg × W => A p.1 p.2.1) :=
      measurable_from_prod_countable_right (fun m => (hA m).comp measurable_fst)
    exact Hm.comp ((hr'.comp measurable_fst).prodMk measurable_snd)
  have hpredict : Measurable (fun p : (U × W) × Vec d => h (r p.1.1) p.2) := by
    have Hm : Measurable (fun p : Msg × Vec d => h p.1 p.2) :=
      measurable_from_prod_countable_right hh
    exact Hm.comp ((hr'.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  refine ⟨⟨?_,?_⟩,?_⟩
  · change Measurable (fun x : U × W =>
      (if A (r x.1) x.2.1 = true then some (h (r x.1)) else none).isSome)
    convert hacc using 1
    ext x
    cases A (r x.1) x.2.1 <;> rfl
  · change Measurable (fun y : (U × W) × Vec d =>
      (if A (r y.1.1) y.1.2.1 = true then some (h (r y.1.1)) else none).getD (fun _ => false) y.2)
    have Hm : Measurable (fun y : (U × W) × Vec d =>
        if A (r y.1.1) y.1.2.1 = true then h (r y.1.1) y.2 else false) :=
      Measurable.ite ((hacc.comp measurable_fst) (measurableSet_singleton true)) hpredict measurable_const
    convert Hm using 1
    ext x
    by_cases h : A (r x.1.1) x.1.2.1 = true <;> simp [h]
  intro P hP g hg hM
  let M := (sampleLaw P p).prod (Measure.dirac ())
  let N := (sampleLaw P n).prod (Measure.dirac ())
  letI : IsProbabilityMeasure (sampleLaw P p) := by unfold sampleLaw; infer_instance
  letI : IsProbabilityMeasure (sampleLaw P n) := by unfold sampleLaw; infer_instance
  letI : IsProbabilityMeasure M := by dsimp [M]; infer_instance
  letI : IsProbabilityMeasure N := by dsimp [N]; infer_instance
  let F : Msg → Set W := fun m => B P m ×ˢ univ
  let E : Set U := Bad P g ×ˢ univ
  have hF (m) : MeasurableSet (F m) := (hBm P m).prod MeasurableSet.univ
  have hFM (m) : N (F m) ≤ β := by
    simp [F,N,Measure.prod_prod,hBb]
  have hEM : M E ≤ α := by
    simp [E,M,Measure.prod_prod]
    exact hBad P hP g hg hM
  apply (measure_mono (t := {x : U × W | x.1 ∈ E ∨ x.2 ∈ F (r x.1)}) ?_).trans
    ((cg_protocol_route_failure M N r hr' F hF E α β hEM hFM).trans hbudget)
  intro x hf
  by_contra hno
  have hs : x.1.1 ∉ Bad P g := fun hu => hno (Or.inl ⟨hu,mem_univ _⟩)
  have hw : x.2.1 ∉ B P (route x.1.1) := fun hu => hno (Or.inr ⟨hu,mem_univ _⟩)
  obtain ⟨ha,hgood⟩ := hGood P hP g hg hM x.1.1 x.2.1 hs hw
  exact hf ⟨h (route x.1.1),by simp [cg_screenVerifier,cg_screenHonest,ha],hgood⟩

end CondGeoVerif
end CGSource118

-- CGJointScreenComplete
section CGSource119

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CondGeoVerif

set_option maxHeartbeats 850000 in
theorem cg_protocol_screen_complete_joint {d n p : ℕ} {Msg : Type}
    (h : Msg → Vec d → Bool) (hh : ∀ m, Measurable (h m))
    (A : Msg → (Fin n → Vec d × Bool) → Bool) (hA : ∀ m, Measurable (A m))
    (route : (Fin p → Vec d × Bool) → Msg)
    (hacc0 : Measurable (fun x : (Fin p → Vec d × Bool) × (Fin n → Vec d × Bool) => A (route x.1) x.2))
    (hpred0 : Measurable (fun x : (Fin p → Vec d × Bool) × Vec d => h (route x.1) x.2))
    (H : Set (Vec d → Bool)) {η ε δ : ℝ} (α β : ℝ≥0∞)
    (budget : α + β ≤ ENNReal.ofReal δ)
    (Qgood : ∀ P : ProbabilityMeasure (Vec d × Bool), GaussMarginal (P : Measure (Vec d × Bool)) →
      ∀ g∈H, IsMassart (P : Measure (Vec d × Bool)) g η →
      ∃ S : Set (Fin p → Vec d × Bool), MeasurableSet S ∧ sampleLaw P p Sᶜ≤ α ∧
        ∀ s∈S, (sampleLaw P n {w | A (route s) w=false}≤ β) ∧
          risk (P : Measure (Vec d × Bool)) (h (route s)) ≤ opt (P : Measure (Vec d × Bool)) H + ε) :
    OMMassartComplete (cg_screenVerifier n h hh A hA) (cg_screenHonest p route) H η ε δ := by
  let U := (Fin p → Vec d × Bool) × Unit
  let W := (Fin n → Vec d × Bool) × Unit
  let a (x : U × W) := A (route x.1.1) x.2.1
  let b (y : (U × W) × Vec d) := h (route y.1.1.1) y.2
  have ha : Measurable a := hacc0.comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hb : Measurable b := hpred0.comp
    ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  refine ⟨⟨?_,?_⟩,?_⟩
  · change Measurable (fun x : U × W =>
      (if a x = true then some (h (route x.1.1)) else none).isSome)
    convert ha using 1
    ext x
    cases a x <;> rfl
  · change Measurable (fun y : (U × W) × Vec d =>
      (if a y.1 = true then some (h (route y.1.1.1)) else none).getD (fun _ => false) y.2)
    have Hm : Measurable (fun y : (U × W) × Vec d =>
        if a y.1=true then b y else false) :=
      Measurable.ite ((ha.comp measurable_fst) (measurableSet_singleton true)) hb measurable_const
    convert Hm using 1
    ext y
    by_cases h : a y.1 = true <;> simp [h,b]
  intro P hP g hg hM
  obtain ⟨S,hS,hBad,hGood⟩ := Qgood P hP g hg hM
  let M := (sampleLaw P p).prod (Measure.dirac ())
  let N := (sampleLaw P n).prod (Measure.dirac ())
  letI : IsProbabilityMeasure (sampleLaw P p) := by unfold sampleLaw; infer_instance
  letI : IsProbabilityMeasure (sampleLaw P n) := by unfold sampleLaw; infer_instance
  letI : IsProbabilityMeasure M := by dsimp [M]; infer_instance
  letI : IsProbabilityMeasure N := by dsimp [N]; infer_instance
  let E : Set U := Sᶜ ×ˢ univ
  let B : Set (U × W) := {x | x.1.1∈S ∧ a x=false}
  have hB : MeasurableSet B := (hS.preimage (measurable_fst.comp measurable_fst)).inter
    (ha (measurableSet_singleton false))
  have hE : M E≤ α := by
    unfold E M
    rwa [Measure.prod_prod,measure_univ,mul_one]
  have hBN : (M.prod N) B≤ β := by
    apply cg_protocol_sections_upper M N hB β
    intro u
    by_cases hu : u.1∈S
    · have E : Prod.mk u ⁻¹' B = {w : Fin n → Vec d × Bool | A (route u.1) w=false} ×ˢ univ := by
        ext w
        change (u.1∈S ∧ A (route u.1) w.1=false) ↔
          (A (route u.1) w.1=false ∧ w.2 ∈ (univ : Set Unit))
        simp [hu]
      rw [E]
      unfold N
      rw [Measure.prod_prod,measure_univ,mul_one]
      exact (hGood u.1 hu).1
    · have E : Prod.mk u ⁻¹' B = ∅ := by
        ext w
        change (u.1∈S ∧ A (route u.1) w.1=false) ↔ _
        simp [hu]
      simp [E]
  have hUnion : (M.prod N) (E ×ˢ univ ∪ B)≤ α+β := by
    refine (measure_union_le _ _).trans (add_le_add ?_ hBN)
    rwa [Measure.prod_prod,measure_univ,mul_one]
  apply (measure_mono (t := E ×ˢ univ ∪ B) ?_).trans (hUnion.trans budget)
  intro x hx
  by_contra hn
  have hs : x.1.1∈S := by
    by_contra hno
    exact hn (Or.inl ⟨⟨hno,mem_univ _⟩,mem_univ _⟩)
  have he : a x=true := by
    by_contra hno
    exact hn (Or.inr ⟨hs,(Bool.not_eq_true _).mp hno⟩)
  exact hx ⟨h (route x.1.1),by simpa [cg_screenVerifier,cg_screenHonest,a] using he,
    (hGood _ hs).2⟩

end CondGeoVerif
end CGSource119

-- CGRankedSquareRootVerifier
section CGSource120

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

abbrev CGSquareMessage (k d N : ℕ) := (Vec k → Bool) × FrameMsg d N

def cgSquareValid {k d N : ℕ} (F₀ : Finset (Vec k→Bool)) (x : CGSquareMessage k d N) : Prop :=
  x.1∈F₀ ∧ k≤ x.2.1.val ∧ x.2.1.val≤ d ∧ x.2.2 ∈ stiefel d x.2.1.val

noncomputable def cgSquarePred {k d N : ℕ} (F₀ : Finset (Vec k→Bool))
    (x : CGSquareMessage k d N) : Vec d → Bool := by
  classical
  exact if x.1∈F₀ then frameRule x.1 (x.2.2*coordFrame x.2.1.val k) else fun _ => false

theorem cg_protocol_square_pred_measurable {k d N : ℕ} {F₀ : Finset (Vec k→Bool)}
    (hf : ∀ f∈F₀,Measurable f) (x : CGSquareMessage k d N) :
    Measurable (cgSquarePred F₀ x) := by
  classical
  by_cases h : x.1∈F₀
  · simp only [cgSquarePred,if_pos h]
    exact (hf _ h).comp (cg_matVec_continuous (x.2.2*coordFrame x.2.1.val k)ᵀ).measurable
  · simp [cgSquarePred,h,measurable_const]

noncomputable def cgSquareAccept {k d N n l : ℕ} {F₀ : Finset (Vec k→Bool)}
    (hf : ∀ f∈F₀,Measurable f) {σ D η : ℝ} (K : CGProbeBook F₀ d N σ D)
    (hη0 : 0< η) (hη1 : η< 1/2) (a t : ℝ)
    (x : CGSquareMessage k d N) (s : CGFitSample d (l*n)) : Bool := by
  classical
  exact if h : cgSquareValid F₀ x then
    cgSquareRootFrameScreen (d:=d) (m:=x.2.1.val) (n:=n) (l:=l) (K.cover x.2.1.val h.2.1).T
      ⟨x.1,h.1⟩ hf hη0 hη1 a t x.2.2 s
  else false

theorem cg_protocol_square_accept_measurable {k d N n l : ℕ} {F₀ : Finset (Vec k→Bool)}
    (hf : ∀ f∈F₀,Measurable f) {σ D η : ℝ} (K : CGProbeBook F₀ d N σ D)
    (hη0 : 0< η) (hη1 : η< 1/2) (a t : ℝ) (x : CGSquareMessage k d N) :
    Measurable (cgSquareAccept (n:=n) (l:=l) hf K hη0 hη1 a t x) := by
  classical
  by_cases h : cgSquareValid F₀ x
  · let S := cgSquareRootFrameScreen (d:=d) (m:=x.2.1.val) (n:=n) (l:=l)
      (K.cover x.2.1.val h.2.1).T ⟨x.1,h.1⟩ hf hη0 hη1 a t x.2.2
    have H : Measurable S := cg_protocol_square_root_frame_screen_measurable (d:=d)
      (m:=x.2.1.val) (n:=n) (l:=l) (K.cover x.2.1.val h.2.1).T ⟨x.1,h.1⟩ hf hη0 hη1 a t x.2.2
    have E : cgSquareAccept (n:=n) (l:=l) hf K hη0 hη1 a t x = S := by
      funext s
      rw [cgSquareAccept,dif_pos h]
    rw [E]
    exact H
  · have E : cgSquareAccept (n:=n) (l:=l) hf K hη0 hη1 a t x = fun _ => false := by
      funext s
      rw [cgSquareAccept,dif_neg h]
    rw [E]
    exact measurable_const

noncomputable def cgSquareVerifier {k d N n l : ℕ} {F₀ : Finset (Vec k→Bool)}
    (hf : ∀ f∈F₀,Measurable f) {σ D η : ℝ} (K : CGProbeBook F₀ d N σ D)
    (hη0 : 0< η) (hη1 : η< 1/2) (a t : ℝ) : OneMsgVerifier d (CGSquareMessage k d N) :=
  cg_screenVerifier (l*n) (cgSquarePred F₀) (cg_protocol_square_pred_measurable hf)
    (cgSquareAccept hf K hη0 hη1 a t) (cg_protocol_square_accept_measurable hf K hη0 hη1 a t)

theorem cg_protocol_square_verifier_proper {k d N n l : ℕ} {F₀ : Finset (Vec k→Bool)}
    (hf : ∀ f∈F₀,Measurable f) {σ D η : ℝ} (K : CGProbeBook F₀ d N σ D)
    (hη0 : 0< η) (hη1 : η< 1/2) (a t : ℝ) :
    ProperIn (cgSquareVerifier (n:=n) (l:=l) hf K hη0 hη1 a t) (↑F₀ : Set (Vec k→Bool)) ∧
      ChecksFrame (cgSquareVerifier (n:=n) (l:=l) hf K hη0 hη1 a t) Prod.snd := by
  classical
  let V := cgSquareVerifier (n:=n) (l:=l) hf K hη0 hη1 a t
  have H (x : CGSquareMessage k d N) (s : CGFitSample d (l*n)) :
      cgSquareAccept hf K hη0 hη1 a t x s=true → cgSquareValid F₀ x := by
    intro hs
    by_contra hv
    simp [cgSquareAccept,hv] at hs
  constructor
  · intro x s w g hg
    by_cases h : cgSquareAccept (n:=n) (l:=l) hf K hη0 hη1 a t x s=true
    · have E : cgSquarePred F₀ x=g := by simpa [cgSquareVerifier,cg_screenVerifier,h] using hg
      let v := H x s h
      refine ⟨x.1,v.1,x.2.2*coordFrame x.2.1.val k,?_,?_⟩
      · exact cg_protocol_stiefel_mul _ _ v.2.2.2 (cg_corr_coord_stiefel v.2.1)
      · rw [← E]
        simp [cgSquarePred,v.1]
    · simp [cgSquareVerifier,cg_screenVerifier,h] at hg
  · intro x s w hx
    by_cases h : cgSquareAccept (n:=n) (l:=l) hf K hη0 hη1 a t x s=true
    · exact (H x s h).2.2.2
    · simp [cgSquareVerifier,cg_screenVerifier,h] at hx

set_option maxHeartbeats 1500000 in
theorem cg_protocol_square_verifier_sound {k d N n l : ℕ} (hk : 1≤ k) {F : Set (Vec k→Bool)}
    (hF : ∀ f∈F,Measurable f) {F₀ : Finset (Vec k→Bool)} (hF₀ : (↑F₀ : Set _) ⊆ F)
    {σ D η : ℝ} (K : CGProbeBook F₀ d N σ D)
    (hη0 : 0< η) (hη1 : η< 1/2)
    (hJ : ∀ f∈F,∀ g∈F,∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A → Jprog 1 f g A η≤ 0)
    (a t ρ ε δ : ℝ) (ha : 0< a) (ht : 0< t)
    (hrad : ∀ f∈F,∃ g∈F₀,cgDisagreement f g≤ ρ)
    (hgap : 2*a+2*Real.sqrt k*t+ρ+σ≤ ε)
    (hn : 2≤ n) (hl : 0< l)
    (hnS : Real.exp (-(n:ℝ)*(a/4)^2/2)≤ 1/16)
    (hnV : ∀ r≤ k,512*4^2*Real.sqrt ((d*r:ℕ):ℝ)/t^2≤ n)
    (hlE : Real.exp (-(9/32)*(l:ℝ))≤ δ) :
    OMSound (cgSquareVerifier (n:=n) (l:=l) (fun f hf => hF f (hF₀ hf)) K hη0 hη1 a t)
      (projClass F d) ε δ := by
  classical
  let hf (f : Vec k→Bool) (h : f∈F₀) := hF f (hF₀ h)
  let pred : CGSquareMessage k d N → Vec d→Bool := cgSquarePred F₀
  let accept := cgSquareAccept (n:=n) (l:=l) hf K hη0 hη1 a t
  let H := projClass F d
  let B (μ : ProbabilityMeasure (Vec d × Bool)) (x : CGSquareMessage k d N) :=
    {s : CGFitSample d (l*n) | accept x s=true ∧
      opt (μ : Measure (Vec d × Bool)) H + ε < risk (μ : Measure (Vec d × Bool)) (pred x)}
  apply cg_protocol_screen_sound pred (cg_protocol_square_pred_measurable hf) accept
    (cg_protocol_square_accept_measurable hf K hη0 hη1 a t) H B
  · intro μ hμ x
    by_cases hv : cgSquareValid F₀ x
    · by_cases hbad : opt (μ : Measure (Vec d × Bool)) H + ε < risk (μ : Measure (Vec d × Bool)) (pred x)
      · let T := (K.cover x.2.1.val hv.2.1).T
        let f : F₀ := ⟨x.1,hv.1⟩
        let P := x.2.2
        let S := cgSquareRootFrameScreen (d:=d) (m:=x.2.1.val) (n:=n) (l:=l) T f hf hη0 hη1 a t P
        let A (i : Fin (F₀.card*T.card)) :=
          scalarStat (μ : Measure (Vec d × Bool)) η f.val P (cgScreenDual (d:=d) (m:=x.2.1.val) T f hf hη0 hη1 i).α
        let V (i : Fin (F₀.card*T.card)) :=
          frob (vecStat (μ : Measure (Vec d × Bool)) f.val P (cgScreenDual (d:=d) (m:=x.2.1.val) T f hf hη0 hη1 i).γ)
        have hbadProbe : ∃ i,a< A i ∨ t< V i := by
          by_contra! hsmall
          have HA (g : F₀) (Z : T) : scalarStat (μ : Measure (Vec d × Bool)) η f.val P
              (cgPairProbeDual (d:=d) (m:=x.2.1.val) T f hf hη0 hη1 g Z).α≤ a := by
            have R := (hsmall ((cgProbeIxEquiv (d:=d) (m:=x.2.1.val) F₀ T).symm (g,Z))).1
            simp only [A,cgScreenDual] at R
            rw [show (cgProbeIxEquiv (d:=d) (m:=x.2.1.val) F₀ T)
                 ((cgProbeIxEquiv (d:=d) (m:=x.2.1.val) F₀ T).symm (g,Z)) = (g,Z)
                 from Equiv.apply_symm_apply _ _] at R
            exact R
          have HV (g : F₀) (Z : T) : frob (vecStat (μ : Measure (Vec d × Bool)) f.val P
              (cgPairProbeDual (d:=d) (m:=x.2.1.val) T f hf hη0 hη1 g Z).γ)≤ t := by
            have R := (hsmall ((cgProbeIxEquiv (d:=d) (m:=x.2.1.val) F₀ T).symm (g,Z))).2
            simp only [V,cgScreenDual] at R
            rw [show (cgProbeIxEquiv (d:=d) (m:=x.2.1.val) F₀ T)
                 ((cgProbeIxEquiv (d:=d) (m:=x.2.1.val) F₀ T).symm (g,Z)) = (g,Z)
                 from Equiv.apply_symm_apply _ _] at R
            exact R
          have Hh := cg_protocol_finite_probe_risk hk hv.2.1 hv.2.2.1 hη0 hη1 F hF F₀ hF₀
            f.val f.property (fun g hg => hJ _ (hF₀ hv.1) g (hF₀ hg))
            P hv.2.2.2 a t ρ σ hrad _ rfl T (K.cover _ hv.2.1).valid
            (fun g hg U hU => (K.cover _ hv.2.1).covers g hg P hv.2.2.2 U hU)
            (cgPairProbeDual (d:=d) (m:=x.2.1.val) T f hf hη0 hη1) μ hμ HA HV
          have E : pred x=frameRule x.1 (x.2.2*coordFrame x.2.1.val k) := by simp [pred,cgSquarePred,hv.1]
          rw [E] at hbad
          have Hfinish : opt (μ : Measure (Vec d × Bool)) (projClass F d) + (2*a+2*Real.sqrt k*t+ρ+σ) ≤
              opt (μ : Measure (Vec d × Bool)) H + ε := by
            change opt (μ : Measure (Vec d × Bool)) H + _ ≤ _
            linarith only [hgap]
          exact (not_lt_of_ge (Hh.trans Hfinish)) hbad
        have HA (s : CGFitSample d (l*n)) : accept x s = S s := by
          unfold accept
          rw [cgSquareAccept,dif_pos hv]
        have E : B μ x = {s | S s=true} := by
          ext s
          change (accept x s=true ∧ _) ↔ S s=true
          rw [HA]
          simp [hbad]
        rw [E]
        have HH := (cg_protocol_square_root_frame_screen_wrong T f hf hη0 hη1 a t P hv.2.2.2
          μ hμ ha ht hn hl hnS (hnV _ (min_le_left _ _))).2 hbadProbe
        exact HH.trans (ENNReal.ofReal_le_ofReal hlE)
      · simp [B,hbad]
    · simp [B,accept,cgSquareAccept,hv]
  · intro μ hμ x s hs hpass
    by_contra! h
    exact hs ⟨hpass,h⟩

end CondGeoVerif
end CGSource120

-- CGRankedScreenRouting
section CGSource121

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

section

variable {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
  [Countable J] {k d N n l : ℕ} {F₀ : Finset (Vec k→Bool)}
variable (hf : ∀ f∈F₀,Measurable f) {σ D η : ℝ} (K : CGProbeBook F₀ d N σ D)
variable (hη0 : 0< η) (hη1 : η< 1/2) (a t : ℝ)
variable (idx : Ω→J) (hi : Measurable idx)
variable (rule : J→F₀) (rank : J→Fin (N+1))
variable (P : (j : J) → Ω → Matrix (Fin d) (Fin (rank j).val) ℝ)
variable (hP : ∀ j a b,Measurable (fun w => P j w a b))
variable (hlo : ∀ j,k≤(rank j).val) (hup : ∀ j,(rank j).val≤ d)
variable (hvalid : ∀ j w,P j w∈stiefel d (rank j).val)

def cgRankedRoute (w : Ω) : CGSquareMessage k d N :=
  ⟨(rule (idx w)).val,⟨rank (idx w),P (idx w) w⟩⟩

include hi hP hlo hup hvalid in
theorem cg_protocol_ranked_route_joint_accept :
    Measurable (fun p : Ω × CGFitSample d (l*n) =>
      cgSquareAccept (n:=n) (l:=l) hf K hη0 hη1 a t (cgRankedRoute idx rule rank P p.1) p.2) := by
  let pass (j : J) (p : Ω × CGFitSample d (l*n)) :=
    cgSquareRootFrameScreen (n:=n) (l:=l) (K.cover (rank j).val (hlo j)).T
      (rule j) hf hη0 hη1 a t (P j p.1) p.2
  have hp (j : J) : Measurable (pass j) :=
    cg_protocol_square_root_frame_screen_joint (n:=n) (l:=l)
      (K.cover (rank j).val (hlo j)).T (rule j) hf hη0 hη1 a t (P j) (hP j)
  have H : Measurable (fun x : J × (Ω × CGFitSample d (l*n)) => pass x.1 x.2) :=
    measurable_from_prod_countable_right hp
  have HA := H.comp (((hi.comp measurable_fst).prodMk measurable_id) :
    Measurable (fun p : Ω × CGFitSample d (l*n) => (idx p.1,p)))
  convert HA using 1
  ext p
  let j := idx p.1
  have E : cgSquareValid F₀ ((rule (idx p.1)).val,⟨rank (idx p.1),P (idx p.1) p.1⟩) :=
    ⟨(rule j).property,hlo j,hup j,hvalid j p.1⟩
  have E' : cgSquareValid F₀ (cgRankedRoute idx rule rank P p.1) := E
  change cgSquareAccept (n:=n) (l:=l) hf K hη0 hη1 a t (cgRankedRoute idx rule rank P p.1) p.2 =
    pass (idx p.1) p
  rw [cgSquareAccept,dif_pos E']
  rfl

include hi hf hP hlo in
theorem cg_protocol_ranked_route_joint_pred :
    Measurable (fun p : Ω × Vec d => cgSquarePred F₀ (cgRankedRoute idx rule rank P p.1) p.2) := by
  let pred (j : J) (p : Ω × Vec d) :=
    frameRule (rule j).val (P j p.1 * coordFrame (rank j).val k) p.2
  have hp (j : J) : Measurable (pred j) := by
    have H (a : Fin k) (b : Fin d) : Measurable (fun w : Ω × Vec d =>
        (P j w.1 * coordFrame (rank j).val k)ᵀ a b) := by
      change Measurable (fun w : Ω × Vec d =>
        (P j w.1 * coordFrame (rank j).val k) b a)
      simp_rw [cg_protocol_anchor_frame_apply (hlo j)]
      exact (hP j b (Fin.castLE (hlo j) a)).comp measurable_fst
    exact (hf _ (rule j).property).comp (cg_protocol_param_matVec _ _ H measurable_snd)
  have H : Measurable (fun x : J × (Ω × Vec d) => pred x.1 x.2) :=
    measurable_from_prod_countable_right hp
  have HA := H.comp (((hi.comp measurable_fst).prodMk measurable_id) :
    Measurable (fun p : Ω × Vec d => (idx p.1,p)))
  convert HA using 1
  ext p
  simp [cgSquarePred,cgRankedRoute,pred,(rule (idx p.1)).property]
  <;> rfl

end

end CondGeoVerif
end CGSource121

-- CGLearnedRisk
section CGSource122

open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace CondGeoVerif

noncomputable def cgLoss {d : ℕ} (f : Vec d → Bool) (x : Vec d × Bool) : ℝ :=
  if f x.1 ≠ x.2 then 1 else 0

theorem cg_loss_measurable {d : ℕ} {f : Vec d → Bool} (hf : Measurable f) :
    Measurable (cgLoss f) :=
  measurable_const.ite (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd).compl
    measurable_const

theorem cg_loss_integral {d : ℕ} (Q : Measure (Vec d × Bool)) {f : Vec d → Bool}
    (hf : Measurable f) :
    (∫ x, cgLoss f x ∂Q) = cgRisk Q f := by
  let A : Set (Vec d × Bool) := {x | f x.1 ≠ x.2}
  have hA : MeasurableSet A := (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd).compl
  have heq : cgLoss f = A.indicator (fun _ => (1 : ℝ)) := by
    funext x; by_cases h : f x.1 = x.2 <;> simp [h, cgLoss, A]
  rw [heq, integral_indicator_const 1 hA]
  simp [cgRisk, A]

noncomputable def cgEmpRisk {d n : ℕ} (f : Vec d → Bool) (xs : Fin n → Vec d × Bool) : ℝ :=
  (∑ i, cgLoss f (xs i))/(n : ℝ)

set_option maxHeartbeats 800000 in
theorem cg_empirical_risk_concentration {d n : ℕ} (hn : 0 < n) (Q : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] (H : Finset (Vec d → Bool)) (hH : ∀ f ∈ H, Measurable f)
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi (fun _ : Fin n => Q)).real
      {xs | ∃ f ∈ H, t < |cgEmpRisk f xs - cgRisk Q f|} ≤
        (H.card : ℝ) * (2 * Real.exp (-(2 * (n : ℝ) * t^2))) := by
  let P := Measure.pi (fun _ : Fin n => Q)
  let X (f : Vec d → Bool) (i : Fin n) (ω : Fin n → Vec d × Bool) := cgLoss f (ω i)
  have hme (f : Vec d → Bool) (hf : f ∈ H) : Measurable (cgLoss f) :=
    cg_loss_measurable (hH f hf)
  have hind (f : Vec d → Bool) (hf : f ∈ H) : iIndepFun (X f) P := by
    exact iIndepFun_pi (μ := fun _ : Fin n => Q) (X := fun _ => cgLoss f)
      (fun _ => (hme f hf).aemeasurable)
  have hm (f : Vec d → Bool) (hf : f ∈ H) (i : Fin n) : Measurable (X f i) :=
    (hme f hf).comp (measurable_pi_apply i)
  have hb (f : Vec d → Bool) (hf : f ∈ H) (i : Fin n) (ω : Fin n → Vec d × Bool) :
      X f i ω ∈ Icc (0 : ℝ) 1 := by
    dsimp [X, cgLoss]
    split <;> norm_num
  have h := cg_uniform_mean_tail (μ := P) H hn X hind hm hb ht
  have he (f : Vec d → Bool) (hf : f ∈ H) (i : Fin n) :
      (∫ xs, X f i xs ∂P) = cgRisk Q f := by
    let e : (Fin n → Vec d × Bool) → Vec d × Bool := Function.eval i
    have mp : MeasurePreserving e P Q := measurePreserving_eval (fun _ : Fin n => Q) i
    change (∫ xs, cgLoss f (e xs) ∂P) = _
    rw [← integral_map mp.measurable.aemeasurable (hme f hf).aestronglyMeasurable,
      mp.map_eq, cg_loss_integral Q (hH f hf)]
  have heq (xs : Fin n → Vec d × Bool) (f : Vec d → Bool) (hf : f ∈ H) :
      cgEmpRisk f xs - cgRisk Q f = (∑ i, (X f i xs - ∫ z, X f i z ∂P)) / (n : ℝ) := by
    simp_rw [he f hf]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold cgEmpRisk
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, X]
    field_simp
  have hset : {xs | ∃ f ∈ H, t < |cgEmpRisk f xs - cgRisk Q f|} =
      {xs | ∃ f ∈ H, t < |(∑ i, (X f i xs - ∫ z, X f i z ∂P)) / (n : ℝ)|} := by
    ext xs
    exact ⟨fun ⟨f,hf,hx⟩ => ⟨f,hf,heq xs f hf ▸ hx⟩,
      fun ⟨f,hf,hx⟩ => ⟨f,hf,(heq xs f hf).symm ▸ hx⟩⟩
  rw [hset]
  exact h

end CondGeoVerif

end CGSource122

-- CGLinearLearner
section CGSource123

open Set MeasureTheory
open scoped Matrix

namespace CondGeoVerif

theorem cg_proj_measurable {d k : ℕ} {F : Set (Vec k → Bool)}
    (hF : ∀ f ∈ F, Measurable f) :
    ∀ h ∈ projClass F d, Measurable h := by
  rintro h ⟨f,hf,W,hW,rfl⟩
  exact (hF f hf).comp (cg_matVec_continuous Wᵀ).measurable

theorem cg_empirical_risk_measurable {d n : ℕ} {f : Vec d → Bool} (hf : Measurable f) :
    Measurable (cgEmpRisk (n := n) f) := by
  apply Measurable.div_const
  exact Finset.measurable_sum _ (fun i _ =>
    (cg_loss_measurable hf).comp (measurable_pi_apply i))

set_option maxHeartbeats 800000 in
/-- Uniform-risk, fixed-alphabet learner in the unconditional linear regime.
It accepts arbitrary label distributions with Gaussian features. -/
theorem cg_linear_projection_learner {k : ℕ} {F : Set (Vec k → Bool)}
    (T : Finset (Vec k → Bool)) (hT : (↑T : Set (Vec k → Bool)) ⊆ F)
    (hF : ∀ f ∈ F, Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hrule : ∀ f ∈ F, ∃ g ∈ T, cgDisagreement f g ≤ ε/4) :
    ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ), (projClass F d).Nonempty →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 →
      ∃ (n : ℕ) (L : (Fin n → Vec d × Bool) → Vec d → Bool),
        0 < n ∧ (n : ℝ) ≤ B * (d + Real.log (1/δ)) ∧ Measurable L ∧
        Measurable (fun p : (Fin n → Vec d × Bool) × Vec d => L p.1 p.2) ∧
        (∀ xs, L xs ∈ projClass (k := k) (↑T : Set (Vec k → Bool)) d) ∧
        ∀ Q : Measure (Vec d × Bool), IsProbabilityMeasure Q → Q.map Prod.fst = gauss d →
          (Measure.pi (fun _ : Fin n => Q)).real
            {xs | ∃ h ∈ projClass F d, cgRisk Q h + ε < cgRisk Q (L xs)} ≤ δ := by
  classical
  obtain ⟨C,hC,hnet⟩ := cg_projection_family_net T hT hF
    (show 0 < ε/2 by linarith) (by
      intro f hf; obtain ⟨g,hg,hfg⟩ := hrule f hf
      exact ⟨g,hg,by linarith⟩)
  let t := ε/4
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨B,hB,hbudget⟩ := cg_exponential_budget (max 1 (T.card : ℝ)) C t
    (le_max_left _ _) hC ht k
  refine ⟨B,hB,?_⟩
  intro d hd δ hδ hδ'
  obtain ⟨H,hproper,hcovers,hcnt⟩ := hnet d
  have hHne : H.Nonempty := by
    obtain ⟨h,hh⟩ := hd
    obtain ⟨g,hg,_⟩ := hcovers h hh
    exact ⟨g,hg⟩
  have hHm (f : Vec d → Bool) (hf : f ∈ H) : Measurable f :=
    cg_proj_measurable (fun g hg => hF g (hT hg)) f (hproper hf)
  obtain ⟨n,hn,hnB,hbound⟩ := hbudget d δ hδ hδ'
  obtain ⟨Csel,hsel,hsingle,hmin⟩ :=
    cg_measurable_finset_argmin H hHne (cgEmpRisk (n := n))
      (fun f hf => cg_empirical_risk_measurable (hHm f hf))
  let L : (Fin n → Vec d × Bool) → Vec d → Bool := fun xs => (Csel xs).val
  have hJoint : Measurable (fun p : (Fin n → Vec d × Bool) × Vec d => L p.1 p.2) := by
    apply measurable_to_countable'
    intro b
    have Hset : (fun p : (Fin n → Vec d × Bool) × Vec d => L p.1 p.2) ⁻¹' {b} =
        ⋃ i : H, (Csel ⁻¹' {i}) ×ˢ (i.val ⁻¹' {b}) := by
      ext w
      constructor
      · intro hw
        exact mem_iUnion.mpr ⟨Csel w.1, rfl, hw⟩
      · intro hw
        obtain ⟨i, hi, hw⟩ := mem_iUnion.mp hw
        have hci : Csel w.1 = i := hi
        show (Csel w.1).val w.2 = b
        rw [hci]
        exact hw
    rw [Hset]
    exact MeasurableSet.iUnion (fun i => (hsingle i).prod (hHm i.val i.property (measurableSet_singleton b)))
  refine ⟨n,L,hn,hnB,measurable_subtype_coe.comp hsel,hJoint,fun xs => hproper (Csel xs).property,?_⟩
  intro Q hQ hmap
  letI : IsProbabilityMeasure Q := hQ
  let P := Measure.pi (fun _ : Fin n => Q)
  have hc := cg_empirical_risk_concentration hn Q H hHm ht
  have hHcnt : (H.card : ℝ) ≤ max 1 (T.card : ℝ) * C^(d*k) :=
    hcnt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hbad : {xs | ∃ h ∈ projClass F d, cgRisk Q h + ε < cgRisk Q (L xs)} ⊆
      {xs | ∃ f ∈ H, t < |cgEmpRisk f xs - cgRisk Q f|} := by
    rintro xs ⟨f,hf,herr⟩
    by_contra! hgood
    have hg (g : Vec d → Bool) (hg : g ∈ H) :
        |cgEmpRisk g xs - cgRisk Q g| ≤ t := by
      exact le_of_not_gt (fun hn => hgood ⟨g,hg,hn⟩)
    obtain ⟨g,hgH,hfg⟩ := hcovers f hf
    have hcomp := cg_risk_le_of_disagreement Q hmap (hHm g hgH) (cg_proj_measurable hF f hf)
    have hcomm : {z | g z ≠ f z} = {z | f z ≠ g z} := by ext z; exact ne_comm
    rw [hcomm] at hcomp
    change cgRisk Q g ≤ cgRisk Q f + cgDisagreement f g at hcomp
    have hnear := cg_empirical_selection (cgRisk Q) (fun u => cgEmpRisk u xs) (↑H : Set _)
      (Csel xs).property (hmin xs) hg g hgH
    change cgRisk Q (L xs) ≤ cgRisk Q g + 2*t at hnear
    dsimp [t] at hnear
    linarith only [herr,hnear,hcomp,hfg]
  exact ((measureReal_mono hbad (measure_ne_top P _)).trans hc).trans
    ((mul_le_mul_of_nonneg_right hHcnt (by positivity)).trans hbound)

end CondGeoVerif

end CGSource123

-- CGHonestFitSelection
section CGSource124

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif
universe u

theorem cg_protocol_history_base_preserving {Ω X : Type u} [MeasurableSpace Ω] [MeasurableSpace X]
    (M : Measure Ω) (P : Measure X) [IsProbabilityMeasure M] [IsProbabilityMeasure P] (t : ℕ) :
    MeasurePreserving (cgHistoryPrefix (Nat.zero_le t)) (cgHistoryLaw M P t) M := by
  induction t with
  | zero =>
    have E : cgHistoryPrefix (Ω:=Ω) (X:=X) (Nat.zero_le 0) = id := by
      funext w
      exact cg_protocol_history_prefix_last w
    rw [E]
    exact MeasurePreserving.id _
  | succ t ih =>
    let R := cgHistoryLaw M P t
    have Hfst : MeasurePreserving (Prod.fst : cgHistory Ω X t × X → cgHistory Ω X t) (R.prod P) R := by
      refine ⟨measurable_fst,?_⟩
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    have E : cgHistoryPrefix (Ω:=Ω) (X:=X) (Nat.zero_le (t+1)) =
        cgHistoryPrefix (Nat.zero_le t) ∘ Prod.fst := by
      funext w
      exact cg_protocol_history_prefix_succ (Nat.zero_le t) w
    rw [E]
    exact ih.comp Hfst

theorem cg_protocol_history_combine_good {Ω X : Type u} [MeasurableSpace Ω] [MeasurableSpace X]
    {I : Type*} [Fintype I] (M : Measure Ω) (P : Measure X)
    [IsProbabilityMeasure M] [IsProbabilityMeasure P] (t : ℕ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet A₀) (A : I → Set (cgHistory Ω X t))
    (hA : ∀ i, MeasurableSet (A i)) (α β : ℝ≥0∞)
    (hM : M A₀ᶜ≤ α) (hμ : ∀ i,cgHistoryLaw M P t (A i)ᶜ≤ β) :
    ∃ G : Set (cgHistory Ω X t), MeasurableSet G ∧
      cgHistoryLaw M P t Gᶜ≤ α+(Fintype.card I:ℝ≥0∞)*β ∧
      ∀ w∈G, cgHistoryPrefix (Nat.zero_le t) w∈A₀ ∧ ∀ i,w∈A i := by
  let R := cgHistoryLaw M P t
  let p : cgHistory Ω X t → Ω := cgHistoryPrefix (Nat.zero_le t)
  let G := (p ⁻¹' A₀) ∩ ⋂ i,A i
  have hp : MeasurePreserving p R M := cg_protocol_history_base_preserving M P t
  refine ⟨G,(hp.measurable hA₀).inter (MeasurableSet.iInter hA),?_,?_⟩
  · have E : Gᶜ = p ⁻¹' A₀ᶜ ∪ ⋃i,(A i)ᶜ := by
      ext w
      simp only [G,Set.mem_compl_iff,Set.mem_inter_iff,Set.mem_preimage,Set.mem_iInter,Set.mem_union,
        Set.mem_iUnion]
      push_neg
      tauto
    have H : R (p ⁻¹' A₀ᶜ) ≤ α := by
      rw [← Measure.map_apply (μ:=R) hp.measurable hA₀.compl,hp.map_eq]
      exact hM
    have K : R (⋃ i,(A i)ᶜ) ≤ (Fintype.card I:ℝ≥0∞)*β := by
      calc
        _ ≤ ∑ i,R (A i)ᶜ := measure_iUnion_fintype_le R _
        _ ≤ ∑ _i : I,β := Finset.sum_le_sum (fun i _ => hμ i)
        _ = _ := by simp
    rw [E]
    exact (measure_union_le _ _).trans (add_le_add H K)
  · rintro w ⟨h,h'⟩
    exact ⟨h,Set.mem_iInter.mp h'⟩

theorem cg_protocol_massart_opt {d k : ℕ} {F : Set (Vec k→Bool)}
    (hF : ∀ f∈F,Measurable f) (μ : Measure (Vec d × Bool)) [IsProbabilityMeasure μ]
    (hμ : GaussMarginal μ) (g : Vec d→Bool) (hg : g∈projClass F d)
    {η : ℝ} (hη0 : 0≤ η) (hη1 : η≤ 1/2) (hMass : IsMassart μ g η) :
    opt μ (projClass F d)=risk μ g := by
  let H := projClass F d
  letI : Nonempty H := ⟨⟨g,hg⟩⟩
  have hg' := cg_proj_measurable hF g hg
  apply le_antisymm
  · change (⨅ h : H,risk μ h.val) ≤ risk μ g
    have hb : BddBelow (Set.range (fun h : H => risk μ h.val)) := by
      refine ⟨0,?_⟩
      rintro a ⟨x,rfl⟩
      exact ENNReal.toReal_nonneg
    exact ciInf_le hb (⟨g,hg⟩ : H)
  · change risk μ g ≤ ⨅ h : H,risk μ h.val
    apply le_ciInf
    intro h
    have hh := cg_proj_measurable hF h.val h.property
    have K := cg_protocol_massart_gap μ hμ g h.val hg' hh hη0 hMass
    have H0 : 0≤(1-2*η)*(gauss d).real {x | g x≠h.val x} :=
      mul_nonneg (by linarith) ENNReal.toReal_nonneg
    linarith only [K,H0]

end CondGeoVerif
end CGSource124

-- CGRankedScreenGood
section CGSource125

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

set_option maxHeartbeats 1300000 in
theorem cg_protocol_square_verifier_good {k d N n l : ℕ} {F₀ : Finset (Vec k→Bool)}
    (hf : ∀ f∈F₀,Measurable f) {σ D η : ℝ} (K : CGProbeBook F₀ d N σ D)
    (hη0 : 0< η) (hη1 : η< 1/2) (a t : ℝ) (ha : 0< a) (ht : 0< t)
    (hn : 2≤ n) (hl : 0< l)
    (hnS : Real.exp (-(n:ℝ)*(a/4)^2/2)≤ 1/16)
    (hnV : ∀ r≤ k,512*4^2*Real.sqrt ((d*r:ℕ):ℝ)/t^2≤ n)
    (μ : ProbabilityMeasure (Vec d × Bool)) (hμ : GaussMarginal (μ : Measure (Vec d × Bool)))
    (f : F₀) (m : Fin (N+1)) (hkm : k≤ m.val) (hmd : m.val≤ d)
    (P : Matrix (Fin d) (Fin m.val) ℝ) (hP : P∈stiefel d m.val)
    (g : Vec d→Bool) (hg : Measurable g)
    (hMass : IsMassart (μ : Measure (Vec d × Bool)) g η)
    (hnear : cgDisagreement g (frameRule f.val (P*coordFrame m.val k))≤ a/2)
    (hV : ∀ i : Fin (F₀.card*(K.cover m.val hkm).T.card),
      frob (vecStat (μ : Measure (Vec d × Bool)) f.val P
        (cgScreenDual (d:=d) (m:=m.val) (K.cover m.val hkm).T f hf hη0 hη1 i).γ)≤ t/4) :
    sampleLaw μ (l*n) {s | cgSquareAccept (n:=n) (l:=l) hf K hη0 hη1 a t
        (f.val,⟨m,P⟩) s=false}≤ ENNReal.ofReal (D*Real.exp (-(9/32)*(l:ℝ))) := by
  classical
  let T := (K.cover m.val hkm).T
  let x : CGSquareMessage k d N := (f.val,⟨m,P⟩)
  have hv : cgSquareValid F₀ x := ⟨f.property,hkm,hmd,hP⟩
  have H := (cg_protocol_square_root_frame_screen_wrong (d:=d) (m:=m.val) T f hf hη0 hη1
    a t P hP μ hμ ha ht hn hl hnS (hnV _ (min_le_left _ _))).1 (fun i => by
      let U := cgScreenDual (d:=d) (m:=m.val) T f hf hη0 hη1 i
      exact ⟨(cg_protocol_honest_scalar_probe μ hμ g hg f.val (hf _ f.property) P U.α
        U.hα U.hαBound hη0.le hMass).trans hnear,hV i⟩)
  have E : {s : CGFitSample d (l*n) | cgSquareAccept hf K hη0 hη1 a t x s=false} =
      {s | cgSquareRootFrameScreen (d:=d) (m:=m.val) (n:=n) (l:=l) T f hf hη0 hη1 a t P s=false} := by
    ext s
    simp only [Set.mem_ofPred_eq,cgSquareAccept,dif_pos hv]
    rfl
  change sampleLaw μ (l*n) {s | cgSquareAccept hf K hη0 hη1 a t x s=false}≤ _
  rw [E]
  exact H.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (K.count m.val hkm (by have := m.isLt; omega)) (by positivity)))

theorem cg_protocol_square_massart_near_risk {k d : ℕ} {F : Set (Vec k→Bool)}
    (hF : ∀ f∈F,Measurable f) (μ : Measure (Vec d × Bool)) [IsProbabilityMeasure μ]
    (hμ : GaussMarginal μ) (g : Vec d→Bool) (hg : g∈projClass F d)
    {η : ℝ} (hη0 : 0≤ η) (hη1 : η≤ 1/2) (hMass : IsMassart μ g η)
    (h : Vec d→Bool) (hh : Measurable h) (ε : ℝ) (close : cgDisagreement g h≤ ε) :
    risk μ h ≤ opt μ (projClass F d)+ε := by
  have hg' := cg_proj_measurable hF g hg
  have H := cg_risk_abs_le_disagreement μ hμ hg' hh
  change |risk μ g - risk μ h| ≤ cgDisagreement g h at H
  have K := (abs_le.mp (H.trans close)).1
  rw [cg_protocol_massart_opt hF μ hμ g hg hη0 hη1 hMass]
  linarith only [K]

end CondGeoVerif
end CGSource125

-- CGFiniteProjectionLearner
section CGSource126

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal Matrix Topology

namespace CondGeoVerif

set_option maxHeartbeats 850000 in
theorem cg_finite_projection_learner {k : ℕ} {F : Set (Vec k → Bool)}
    (T : Finset (Vec k → Bool)) (hT : (↑T : Set (Vec k → Bool)) ⊆ F)
    (hF : ∀ f ∈ F, Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hrule : ∀ f ∈ F, ∃ g ∈ T, cgDisagreement f g ≤ ε/4) :
    ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ), (projClass F d).Nonempty →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 →
      ∃ (n : ℕ) (L : (Fin n → Vec d × Bool) → Vec d → Bool),
        0 < n ∧ (n : ℝ) ≤ B * (d + Real.log (1/δ)) ∧ Measurable L ∧
        Measurable (fun p : (Fin n → Vec d × Bool) × Vec d => L p.1 p.2) ∧
        Set.Finite (Set.range L) ∧
        (∀ h, MeasurableSet {xs | L xs = h}) ∧
        (∀ xs, L xs ∈ projClass (k := k) (↑T : Set (Vec k → Bool)) d) ∧
        ∀ Q : Measure (Vec d × Bool), IsProbabilityMeasure Q → Q.map Prod.fst = gauss d →
          (Measure.pi (fun _ : Fin n => Q)).real
            {xs | ∃ h ∈ projClass F d, cgRisk Q h + ε < cgRisk Q (L xs)} ≤ δ := by
  classical
  obtain ⟨C,hC,hnet⟩ := cg_projection_family_net T hT hF
    (show 0 < ε/2 by linarith) (by
      intro f hf; obtain ⟨g,hg,hfg⟩ := hrule f hf
      exact ⟨g,hg,by linarith⟩)
  let t := ε/4
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨B,hB,hbudget⟩ := cg_exponential_budget (max 1 (T.card : ℝ)) C t
    (le_max_left _ _) hC ht k
  refine ⟨B,hB,?_⟩
  intro d hd δ hδ hδ'
  obtain ⟨H,hproper,hcovers,hcnt⟩ := hnet d
  have hHne : H.Nonempty := by
    obtain ⟨h,hh⟩ := hd
    obtain ⟨g,hg,_⟩ := hcovers h hh
    exact ⟨g,hg⟩
  have hHm (f : Vec d → Bool) (hf : f ∈ H) : Measurable f :=
    cg_proj_measurable (fun g hg => hF g (hT hg)) f (hproper hf)
  obtain ⟨n,hn,hnB,hbound⟩ := hbudget d δ hδ hδ'
  obtain ⟨Csel,hsel,hsingle,hmin⟩ :=
    cg_measurable_finset_argmin H hHne (cgEmpRisk (n := n))
      (fun f hf => cg_empirical_risk_measurable (hHm f hf))
  let L : (Fin n → Vec d × Bool) → Vec d → Bool := fun xs => (Csel xs).val
  have hJoint : Measurable (fun p : (Fin n → Vec d × Bool) × Vec d => L p.1 p.2) := by
    apply measurable_to_countable'
    intro b
    have Hset : (fun p : (Fin n → Vec d × Bool) × Vec d => L p.1 p.2) ⁻¹' {b} =
        ⋃ i : H, (Csel ⁻¹' {i}) ×ˢ (i.val ⁻¹' {b}) := by
      ext w
      constructor
      · intro hw
        exact mem_iUnion.mpr ⟨Csel w.1, rfl, hw⟩
      · intro hw
        obtain ⟨i, hi, hw⟩ := mem_iUnion.mp hw
        have hci : Csel w.1 = i := hi
        show (Csel w.1).val w.2 = b
        rw [hci]
        exact hw
    rw [Hset]
    exact MeasurableSet.iUnion (fun i => (hsingle i).prod (hHm i.val i.property (measurableSet_singleton b)))
  have hLfin : Set.Finite (Set.range L) := H.finite_toSet.subset (by
    rintro _ ⟨xs,rfl⟩
    exact (Csel xs).property)
  have hpick (h : Vec d → Bool) : MeasurableSet {xs | L xs = h} := by
    by_cases hH : h ∈ H
    · have hset : {xs | L xs = h} = Csel ⁻¹' ({⟨h,hH⟩} : Set H) := by
        ext xs
        simp [L,Subtype.ext_iff]
      rw [hset]
      exact hsingle _
    · have hset : {xs | L xs = h} = ∅ := by
        ext xs
        simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
        intro hx
        exact hH (hx ▸ (Csel xs).property)
      rw [hset]
      exact MeasurableSet.empty
  refine ⟨n,L,hn,hnB,measurable_subtype_coe.comp hsel,hJoint,hLfin,hpick,
    fun xs => hproper (Csel xs).property,?_⟩
  intro Q hQ hmap
  letI : IsProbabilityMeasure Q := hQ
  let P := Measure.pi (fun _ : Fin n => Q)
  have hc := cg_empirical_risk_concentration hn Q H hHm ht
  have hHcnt : (H.card : ℝ) ≤ max 1 (T.card : ℝ) * C^(d*k) :=
    hcnt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hbad : {xs | ∃ h ∈ projClass F d, cgRisk Q h + ε < cgRisk Q (L xs)} ⊆
      {xs | ∃ f ∈ H, t < |cgEmpRisk f xs - cgRisk Q f|} := by
    rintro xs ⟨f,hf,herr⟩
    by_contra! hgood
    have hg (g : Vec d → Bool) (hg : g ∈ H) :
        |cgEmpRisk g xs - cgRisk Q g| ≤ t := by
      exact le_of_not_gt (fun hn => hgood ⟨g,hg,hn⟩)
    obtain ⟨g,hgH,hfg⟩ := hcovers f hf
    have hcomp := cg_risk_le_of_disagreement Q hmap (hHm g hgH) (cg_proj_measurable hF f hf)
    have hcomm : {z | g z ≠ f z} = {z | f z ≠ g z} := by ext z; exact ne_comm
    rw [hcomm] at hcomp
    change cgRisk Q g ≤ cgRisk Q f + cgDisagreement f g at hcomp
    have hnear := cg_empirical_selection (cgRisk Q) (fun u => cgEmpRisk u xs) (↑H : Set _)
      (Csel xs).property (hmin xs) hg g hgH
    change cgRisk Q (L xs) ≤ cgRisk Q g + 2*t at hnear
    dsimp [t] at hnear
    linarith only [herr,hnear,hcomp,hfg]
  exact ((measureReal_mono hbad (measure_ne_top P _)).trans hc).trans
    ((mul_le_mul_of_nonneg_right hHcnt (by positivity)).trans hbound)


end CondGeoVerif
end CGSource126

-- CGMassartInitialFrame
section CGSource127

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

structure CGInitialFrameRoute {k : ℕ} (d n : ℕ) (F₀ : Finset (Vec k→Bool)) where
  rule : CGFitSample d n → F₀
  frame : CGMeasFrame (CGFitSample d n) d k
  ruleFiber : ∀ f : F₀,MeasurableSet {s | rule s=f}

set_option maxHeartbeats 1300000 in
theorem cg_protocol_initial_massart_frame {k : ℕ} {F : Set (Vec k→Bool)}
    (F₀ : Finset (Vec k→Bool)) (hF₀ : (↑F₀ : Set _) ⊆ F)
    (hF : ∀ f∈F,Measurable f) {η ρ : ℝ} (hη0 : 0< η) (hη1 : η< 1/2) (hρ : 0< ρ)
    (hcover : ∀ f∈F,∃ g∈F₀,cgDisagreement f g≤((1-2*η)*ρ)/4) :
    ∃ C : ℝ, 0< C ∧ ∀ d : ℕ, (projClass F d).Nonempty →
      ∀ δ : ℝ, 0< δ → δ≤ 1/4 →
      ∃ (n : ℕ) (L : CGInitialFrameRoute d n F₀),
        0< n ∧ (n:ℝ)≤ C*(d+Real.log (1/δ)) ∧
        ∀ μ : ProbabilityMeasure (Vec d × Bool), GaussMarginal (μ : Measure (Vec d × Bool)) →
          ∀ h∈projClass F d, IsMassart (μ : Measure (Vec d × Bool)) h η →
            ∃ Good : Set (CGFitSample d n), MeasurableSet Good ∧
              sampleLaw μ n Goodᶜ≤ ENNReal.ofReal δ ∧
              ∀ s∈Good,
                cgDisagreement h (frameRule (L.rule s).val (L.frame.P s))≤ ρ := by
  classical
  let e := (1-2*η)*ρ
  have he : 0< e := mul_pos (by linarith) hρ
  obtain ⟨C,hC,H⟩ := cg_finite_projection_learner F₀ hF₀ hF he hcover
  refine ⟨C,hC,fun d hd δ hδ hδ' => ?_⟩
  obtain ⟨n,L,hn,hs,hm,hmjoint,fin,hfib,hprop,Hrisk⟩ := H d hd δ hδ hδ'
  let R := Set.range L
  letI : MeasurableSpace R := ⊤
  letI : DiscreteMeasurableSpace R := ⟨fun _ => trivial⟩
  haveI : Finite R := fin.to_subtype
  let pick (s : CGFitSample d n) : R := ⟨L s,⟨s,rfl⟩⟩
  have hpick : Measurable pick := by
    apply measurable_to_countable'
    intro x
    have H : pick ⁻¹' ({x} : Set R) = {s | L s=x.val} := by
      ext s
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_setOf_eq,pick,Subtype.ext_iff]
    rw [H]
    exact hfib x.val
  have Hrep (y : R) : ∃ f∈F₀,∃ W∈stiefel d k,y.val=frameRule f W := by
    obtain ⟨s,hs⟩ := y.property
    rw [← hs]
    exact hprop s
  choose f hfg W hW hrep using Hrep
  let f' (y : R) : F₀ := ⟨f y,hfg y⟩
  let G (s : CGFitSample d n) := f' (pick s)
  let P (s : CGFitSample d n) := W (pick s)
  have hP (i j) : Measurable (fun s => P s i j) :=
    (Measurable.of_discrete (f:=fun y => W y i j)).comp hpick
  have hG (x : F₀) : MeasurableSet {s | G s=x} := by
    change MeasurableSet (pick ⁻¹' {y : R | f' y=x})
    exact hpick MeasurableSet.of_discrete
  let out : CGInitialFrameRoute d n F₀ := ⟨G,⟨P,hP,fun s => hW (pick s)⟩,hG⟩
  refine ⟨n,out,hn,hs,?_⟩
  intro μ hμ h hh hMass
  let bad := {s : CGFitSample d n | risk (μ : Measure (Vec d × Bool)) h+e <
    risk (μ : Measure (Vec d × Bool)) (L s)}
  have hbad : MeasurableSet bad := by
    change MeasurableSet (pick ⁻¹' {y : R | risk (μ : Measure (Vec d × Bool)) h+e <
      risk (μ : Measure (Vec d × Bool)) y.val})
    exact hpick MeasurableSet.of_discrete
  haveI : IsProbabilityMeasure (sampleLaw μ n) := by unfold sampleLaw; infer_instance
  have Hbad : sampleLaw μ n bad ≤ ENNReal.ofReal δ := by
    have H := cg_protocol_real_to_measure_upper (sampleLaw μ n)
      (Hrisk μ (by infer_instance) hμ)
    refine (measure_mono (t:={xs | ∃ h∈projClass F d, cgRisk μ h+e< cgRisk μ (L xs)}) ?_).trans H
    intro s hs
    exact ⟨h,hh,hs⟩
  refine ⟨badᶜ,hbad.compl,by simpa using Hbad,?_⟩
  intro s hgood
  have hnear : risk (μ : Measure (Vec d × Bool)) (L s) -
      risk (μ : Measure (Vec d × Bool)) h ≤ e := by
    change ¬ (risk (μ : Measure (Vec d × Bool)) h+e < risk (μ : Measure (Vec d × Bool)) (L s)) at hgood
    linarith only [le_of_not_gt hgood]
  have hLm := cg_proj_measurable (fun g hg => hF g (hF₀ hg)) (L s) (hprop s)
  have hhM := cg_proj_measurable hF h hh
  have gap := cg_protocol_massart_gap (μ : Measure (Vec d × Bool)) hμ h (L s) hhM hLm hη0.le hMass
  have HE : 0 < 1-2*η := by linarith
  have E : cgDisagreement h (L s)≤ ρ := by
    apply le_of_mul_le_mul_left _ HE
    exact gap.trans hnear
  have hn := hrep (pick s)
  change L s = frameRule (out.rule s).val (out.frame.P s) at hn
  rwa [← hn]

end CondGeoVerif
end CGSource127

-- CGSquareRootHonestComplete
section CGSource128

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

set_option maxHeartbeats 2200000 in
theorem cg_protocol_square_verifier_complete
    {k d N T q n l n₀ : ℕ} (hk : 1≤ k) (hT : k+T≤ d) (hN : k+T≤ N)
    {F : Set (Vec k→Bool)} (hF : ∀ f∈F,Measurable f)
    {F₀ : Finset (Vec k→Bool)} (hF₀ : (↑F₀ : Set _) ⊆ F)
    {σ D η : ℝ} (K : CGProbeBook F₀ d N σ D) (hη0 : 0< η) (hη1 : η< 1/2)
    (a t z ξ ε δ : ℝ) (ha : 0< a) (ht : 0< t) (hz : 0< z) (hξ : 0< ξ)
    (hae : a/2≤ ε) (hzξ : z+ξ≤ t/4)
    (hrate : ∀ j< T, ξ≤ z/Real.sqrt (cgFitRank k d j)-ξ)
    (hcap : k+T=d ∨ 16<(T:ℝ)*ξ^2)
    (hn : 2≤ n) (hl : 0< l)
    (hnS : Real.exp (-(n:ℝ)*(a/4)^2/2)≤ 1/16)
    (hnV : ∀ r≤ k,512*4^2*Real.sqrt ((d*r:ℕ):ℝ)/t^2≤ n)
    (α β θ : ℝ≥0∞)
    (hfit : ∀ j< T, ENNReal.ofReal (D*(2*5^(d*cgFitRank k d j)*
      Real.exp (-((q:ℝ)*ξ^2)/(64*4^2))))≤ β)
    (hv : ENNReal.ofReal (D*Real.exp (-(9/32)*(l:ℝ)))≤ θ)
    (hbudget : (α+(F₀.card:ℝ≥0∞)*((T:ℝ≥0∞)*β))+θ≤ ENNReal.ofReal δ)
    (L : CGInitialFrameRoute d n₀ F₀)
    (hL : ∀ μ : ProbabilityMeasure (Vec d × Bool), GaussMarginal (μ : Measure (Vec d × Bool)) →
      ∀ g∈projClass F d, IsMassart (μ : Measure (Vec d × Bool)) g η →
        ∃ Good : Set (CGFitSample d n₀), MeasurableSet Good ∧ sampleLaw μ n₀ Goodᶜ≤ α ∧
          ∀ s∈Good,cgDisagreement g (frameRule (L.rule s).val (L.frame.P s))≤ a/2) :
    ∃ Hon : HonestProver d (CGSquareMessage k d N),
      Hon.mP=cgHistorySize n₀ q T ∧
      OMMassartComplete
        (cgSquareVerifier (n:=n) (l:=l) (fun f hf => hF f (hF₀ hf)) K hη0 hη1 a t)
        Hon (projClass F d) η ε δ := by
  classical
  let hf (f : Vec k→Bool) (h : f∈F₀) := hF f (hF₀ h)
  let Ω := CGFitSample d n₀
  let Hist := cgFitHistory Ω d q T
  have book (f : F₀) := cg_protocol_honest_book_route (n:=q) hf K hη0 hη1 f L.frame hk hT hN
    z ξ hz hξ hrate hcap β hfit
  choose pick P hPick hP hSt hAn hGood using book
  let J := F₀ × Fin (T+1)
  letI : MeasurableSpace J := ⊤
  letI : DiscreteMeasurableSpace J := ⟨fun _ => trivial⟩
  let base : Hist → Ω := cgHistoryPrefix (Nat.zero_le T)
  have hbase : Measurable base := cg_protocol_history_prefix_measurable (Nat.zero_le T)
  let idx (w : Hist) : J := (L.rule (base w),pick (L.rule (base w)) w)
  have hidx : Measurable idx := by
    apply measurable_to_countable'
    intro j
    have H : idx ⁻¹' ({j} : Set J) = (base ⁻¹' {s | L.rule s=j.1}) ∩ {w | pick j.1 w=j.2} := by
      ext w
      rcases j with ⟨g,i⟩
      change ((L.rule (base w),pick (L.rule (base w)) w) : J) = (g,i) ↔
        L.rule (base w)=g ∧ pick g w=i
      generalize L.rule (base w)=f
      constructor
      · intro e
        have h : f=g := congrArg Prod.fst e
        subst g
        exact ⟨rfl,congrArg Prod.snd e⟩
      · rintro ⟨rfl,h⟩
        exact congrArg (fun a => (f,a)) h
    rw [H]
    exact (hbase (L.ruleFiber j.1)).inter ((hPick j.1) (measurableSet_singleton _))
  let rank (j : J) : Fin (N+1) := ⟨k+j.2.val,by
    have := j.2.isLt
    omega⟩
  let Q (j : J) (w : Hist) : Matrix (Fin d) (Fin (rank j).val) ℝ := P j.1 j.2 w
  have hQ (j : J) (i : Fin d) (b : Fin (rank j).val) : Measurable (fun w => Q j w i b) :=
    hP j.1 j.2 i b
  have hlo (j : J) : k≤(rank j).val := Nat.le_add_right _ _
  have hup (j : J) : (rank j).val≤ d := by
    have := j.2.isLt
    dsimp [rank]
    omega
  have hV (j : J) (w : Hist) : Q j w∈stiefel d (rank j).val := hSt j.1 j.2 w
  let routeH := cgRankedRoute idx Prod.fst rank Q
  let split : CGFitSample d (cgHistorySize n₀ q T)→Hist := cgSplitHistorySample n₀ q T
  have hsplit : Measurable split := by
    exact (cg_protocol_split_history_sample (Measure.dirac ((0:Vec d),false)) n₀ q T).measurable
  let route := routeH ∘ split
  have haJ := cg_protocol_ranked_route_joint_accept (n:=n) (l:=l) hf K hη0 hη1 a t
    idx hidx Prod.fst rank Q hQ hlo hup hV
  have hpJ := cg_protocol_ranked_route_joint_pred hf idx hidx Prod.fst rank Q hQ hlo
  refine ⟨cg_screenHonest (cgHistorySize n₀ q T) route,rfl,?_⟩
  have haR : Measurable (fun x : CGFitSample d (cgHistorySize n₀ q T) × CGFitSample d (l*n) => cgSquareAccept (n:=n) (l:=l) hf K hη0 hη1 a t (route x.1) x.2) :=
    haJ.comp ((hsplit.comp measurable_fst).prodMk measurable_snd)
  have hpR : Measurable (fun x : CGFitSample d (cgHistorySize n₀ q T) × Vec d => cgSquarePred F₀ (route x.1) x.2) :=
    hpJ.comp ((hsplit.comp measurable_fst).prodMk measurable_snd)
  apply cg_protocol_screen_complete_joint (cgSquarePred F₀) (cg_protocol_square_pred_measurable hf)
    (cgSquareAccept (n:=n) (l:=l) hf K hη0 hη1 a t) (cg_protocol_square_accept_measurable (n:=n) (l:=l) hf K hη0 hη1 a t)
    route haR hpR (projClass F d) _ θ hbudget
  · intro μ hμ g hg hMass
    let M := sampleLaw μ n₀
    let S := sampleLaw μ q
    have hM : IsProbabilityMeasure M := by unfold M sampleLaw; infer_instance
    have hS : IsProbabilityMeasure S := by unfold S sampleLaw; infer_instance
    obtain ⟨A₀,hA₀,hα,hAne⟩ := hL μ hμ g hg hMass
    have hhbook (f : F₀) := hGood f M μ hμ
    choose A hA hB hSmall using hhbook
    obtain ⟨G,hG,hGM,HG⟩ := cg_protocol_history_combine_good M S T A₀ hA₀ A hA α
      ((T:ℝ≥0∞)*β) hα hB
    let Good := split ⁻¹' G
    have hLw : MeasurePreserving split (sampleLaw μ (cgHistorySize n₀ q T)) (cgHistoryLaw M S T) :=
      cg_protocol_split_history_sample (μ : Measure (Vec d × Bool)) n₀ q T
    refine ⟨Good,hsplit hG,?_,?_⟩
    · change sampleLaw μ (cgHistorySize n₀ q T) (split ⁻¹' Gᶜ) ≤ _
      rw [← Measure.map_apply hsplit hG.compl,hLw.map_eq]
      simpa only [Fintype.card_coe] using hGM
    · intro s hs
      let w := split s
      have hw : w∈G := hs
      let f := L.rule (base w)
      let j := pick f w
      let v := P f j w
      let m := rank (f,j)
      have V : route s=(f.val,⟨m,v⟩) := rfl
      have hnear := hAne (base w) (HG w hw).1
      have he := hAn f j w
      have e1 : coordFrame k k = (1:Matrix (Fin k) (Fin k) ℝ) := by
        ext i j
        simp [coordFrame,Matrix.one_apply,Fin.ext_iff]
      rw [e1,Matrix.mul_one] at he
      have close : cgDisagreement g (frameRule f.val (v*coordFrame m.val k)) ≤ a/2 :=
        by rw [he]; exact hnear
      have hgM := cg_proj_measurable hF g hg
      have HH := cg_protocol_square_verifier_good (n:=n) (l:=l) hf K hη0 hη1
        a t ha ht hn hl hnS hnV μ hμ f m (hlo (f,j)) (hup (f,j)) v (hSt f j w)
        g hgM hMass close (fun i => (hSmall f w ((HG w hw).2 f) i).trans hzξ)
      have hp : cgSquarePred F₀ (route s) = frameRule f.val (v*coordFrame m.val k) := by
        rw [V]; simp [cgSquarePred,f.property]
      constructor
      · rw [V]
        exact HH.trans hv
      · rw [hp]
        exact cg_protocol_square_massart_near_risk hF μ hμ g hg hη0.le hη1.le hMass _
          ((hf _ f.property).comp (cg_matVec_continuous (v*coordFrame m.val k)ᵀ).measurable)
          ε (close.trans hae)

end CondGeoVerif
end CGSource128

-- CGSquareRootThresholds
section CGSource129

namespace CondGeoVerif

theorem cg_protocol_square_root_thresholds (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (t ξ CK : ℝ) (L : ℕ),
      0 < t ∧ 0 < ξ ∧
      t/8+ξ ≤ t/4 ∧
      2*Real.sqrt k*t = ε/4 ∧
      (∀ r : ℕ, 0 < r → r ≤ k → ξ ≤ (t/8)/Real.sqrt r - ξ) ∧
      16 < (L:ℝ)*ξ^2 ∧
      ((k+L:ℕ):ℝ) ≤ k+CK/ε^2 := by
  let c := Real.sqrt (k:ℝ)
  have hc : 1 ≤ c := by
    have H : (1:ℝ) ≤ k := by exact_mod_cast hk
    simpa [c] using Real.sqrt_le_sqrt H
  have hcpos : 0 < c := by linarith
  have hc2 : c^2=(k:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  let t := ε/(8*c)
  let ξ := t/(16*c)
  let L : ℕ := ⌊16/ξ^2⌋₊+1
  let CK := 16*(128*(k:ℝ))^2+1
  have ht : 0 < t := by unfold t; positivity
  have hx : 0 < ξ := by unfold ξ; positivity
  have hx2 : 0 < ξ^2 := sq_pos_of_pos hx
  have hξ : ξ ≤ t/16 := by
    unfold ξ
    exact div_le_div_of_nonneg_left ht.le (by norm_num) (by linarith)
  refine ⟨t,ξ,CK,L,ht,hx,by linarith,?_,?_,?_,?_⟩
  · change 2*c*t=ε/4
    unfold t
    field_simp [hcpos.ne']
    <;> ring
  · intro r hr hrk
    have hs : 0 < Real.sqrt (r:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hr)
    have hsc : Real.sqrt (r:ℝ) ≤ c := Real.sqrt_le_sqrt (by exact_mod_cast hrk)
    have H := div_le_div_of_nonneg_left (show 0 ≤ t/8 by positivity) hs hsc
    have E : (t/8)/c = 2*ξ := by
      unfold ξ
      field_simp [hcpos.ne']
      <;> ring
    rw [E] at H
    linarith
  · exact (div_lt_iff₀ hx2).mp (by
      unfold L
      push_cast
      exact Nat.lt_floor_add_one _)
  · have H : (L:ℝ) ≤ 16/ξ^2+1 := by
      unfold L
      push_cast
      have HF : (⌊16/ξ^2⌋₊:ℝ) ≤ 16/ξ^2 := Nat.floor_le (by positivity)
      linarith only [HF]
    have hxe : ξ=ε/(128*(k:ℝ)) := by
      unfold ξ t
      rw [← hc2]
      field_simp [hcpos.ne']
      <;> ring
    have hn : (k:ℝ) ≠ 0 := by
      exact_mod_cast (show k ≠ 0 by omega)
    rw [hxe] at H
    push_cast
    suffices (L:ℝ) ≤ CK/ε^2 by linarith
    refine H.trans ?_
    unfold CK
    have he2 : 0 < ε^2 := sq_pos_of_pos hε
    rw [div_pow,div_div_eq_mul_div]
    apply (le_div_iff₀ he2).mpr
    have E : (16*(128*(k:ℝ))^2/ε^2+1)*ε^2 =
        16*(128*(k:ℝ))^2+ε^2 := by field_simp [hε.ne']
    rw [E]
    linarith only [pow_le_pow_left₀ hε.le hε1.le 2,show (1:ℝ)^2=1 by norm_num]

end CondGeoVerif
end CGSource129

-- CGMatrixNormBudget
section CGSource130

namespace CondGeoVerif

theorem cg_protocol_matrix_norm_block_budget (k : ℕ) {B t : ℝ} (hB : 0 < B) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      ∃ n : ℕ, 2 ≤ n ∧ (n:ℝ) ≤ C*Real.sqrt d ∧
        ∀ r ≤ k, 512*B^2*Real.sqrt ((d*r:ℕ):ℝ)/t^2 ≤ (n:ℝ) := by
  let c := 512*B^2*Real.sqrt k / t^2
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c+2,by positivity,?_⟩
  intro d hd
  let z := c*Real.sqrt d
  let n := max 2 ⌈z⌉₊
  have hz : 0 ≤ z := by unfold z; positivity
  have hs : 1 ≤ Real.sqrt d := by
    have H : (1:ℝ) ≤ d := by exact_mod_cast hd
    simpa using Real.sqrt_le_sqrt H
  refine ⟨n,le_max_left _ _,?_ ,?_⟩
  · have hn : (n:ℝ) ≤ z+2 := by
      change ((max 2 ⌈z⌉₊ : ℕ):ℝ) ≤ _
      rw [Nat.cast_max]
      apply max_le
      · norm_num
        linarith
      · linarith only [Nat.ceil_lt_add_one hz]
    exact hn.trans (by dsimp only [z]; nlinarith only [hs])
  · intro r hr
    have Hr : Real.sqrt (r:ℝ) ≤ Real.sqrt k := Real.sqrt_le_sqrt (by exact_mod_cast hr)
    have H : 512*B^2*Real.sqrt ((d*r:ℕ):ℝ)/t^2 ≤ z := by
      rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg d)]
      unfold z c
      calc
        _ = (512*B^2*Real.sqrt r / t^2)*Real.sqrt d := by ring
        _ ≤ _ := by gcongr
    have K : (⌈z⌉₊:ℝ) ≤ (n:ℝ) := by exact_mod_cast le_max_right (2:ℕ) ⌈z⌉₊
    exact H.trans ((Nat.le_ceil z).trans K)

end CondGeoVerif
end CGSource130

-- CGSquareRootSampleBudget
section CGSource131

namespace CondGeoVerif

theorem cg_protocol_matrix_scalar_block_budget (k : ℕ) {B a t : ℝ}
    (hB : 0 < B) (ha : 0 < a) (ht : 0 < t) :
    ∃ C : ℝ, 0< C ∧ ∀ d : ℕ, 1≤ d →
      ∃ n : ℕ, 2≤ n ∧ (n:ℝ)≤ C*Real.sqrt d ∧
        Real.exp (-(n:ℝ)*(a/4)^2/2)≤ 1/16 ∧
        ∀ r≤ k, 512*B^2*Real.sqrt ((d*r:ℕ):ℝ)/t^2 ≤ (n:ℝ) := by
  obtain ⟨C,hC,H⟩ := cg_protocol_matrix_norm_block_budget k hB ht
  let e := (a/4)^2/2
  have he : 0< e := by unfold e; positivity
  let L : ℕ := ⌈Real.log 16 / e⌉₊
  let C' := C+(L:ℝ)
  have hc : 0< C' := by unfold C'; positivity
  refine ⟨C',hc,fun d hd => ?_⟩
  obtain ⟨n,hn,hnc,hnv⟩ := H d hd
  refine ⟨n+L,hn.trans (Nat.le_add_right n L),?_,?_,?_⟩
  · have hs : 1≤ Real.sqrt d := by
      have K : (1:ℝ)≤ d := by exact_mod_cast hd
      simpa using Real.sqrt_le_sqrt K
    have H0 := mul_le_mul_of_nonneg_left hs (show 0≤(L:ℝ) by positivity)
    dsimp [C']
    push_cast
    nlinarith only [H0,hnc]
  · have H0 : Real.log 16 / e ≤ (L:ℝ) := Nat.le_ceil _
    have H1 : Real.log 16 ≤ (L:ℝ)*e := (div_le_iff₀ he).mp H0
    have H2 : (L:ℝ) ≤ ((n+L:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left L n
    have H3 := mul_le_mul_of_nonneg_right H2 he.le
    have Hexp : Real.exp (-Real.log 16) = (1:ℝ)/16 := by
      rw [Real.exp_neg,Real.exp_log (by norm_num)]
      norm_num
    rw [← Hexp]
    apply Real.exp_le_exp.mpr
    change -((n+L:ℕ):ℝ)*(a/4)^2/2 ≤ -Real.log 16
    dsimp [e] at H1 H3
    linarith only [H1,H3]
  · intro r hr
    exact (hnv r hr).trans (by exact_mod_cast Nat.le_add_right n L)

theorem cg_protocol_repeat_count_budget {D : ℝ} (hD : 1≤ D) :
    ∃ C : ℝ, 0< C ∧ ∀ δ : ℝ, 0< δ → δ≤ 1/4 →
      ∃ m : ℕ, 0< m ∧ (m:ℝ)≤ C*Real.log (1/δ) ∧
        D*Real.exp (-(9/32)*(m:ℝ))≤ δ/2 := by
  let L := Real.log 4
  have hL : 0< L := Real.log_pos (by norm_num)
  let C : ℝ := (32/9)*(1+Real.log (2*D)/L)+1/L
  have HC : 0< C := by
    have HD : 0≤ Real.log (2*D) := Real.log_nonneg (by linarith)
    unfold C
    positivity
  refine ⟨C,HC,fun δ hδ hδ' => ?_⟩
  let v := δ/(2*D)
  have hv : 0< v := by unfold v; positivity
  have hv1 : v< 1 := by unfold v; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  obtain ⟨hm,hb⟩ := cg_protocol_split_amplify_budget hv hv1
  let m : ℕ := ⌈(32/9)*Real.log (1/v)⌉₊
  refine ⟨m,hm,?_,?_⟩
  · have HD : 0≤ Real.log (2*D) := Real.log_nonneg (by linarith)
    have Hδ : L≤ Real.log (1/δ) := Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).mpr
      (by linarith))
    have E : Real.log (1/v) = Real.log (2*D)+Real.log (1/δ) := by
      have E : 1/v=(2*D)*(1/δ) := by unfold v; field_simp [hδ.ne',show D≠0 by linarith]
      rw [E,Real.log_mul (by positivity) (by positivity)]
    have hpos : 0≤(32/9:ℝ)*Real.log (1/v) := by
      rw [E]
      exact mul_nonneg (by norm_num) (add_nonneg HD (hL.le.trans Hδ))
    have HB := (Nat.ceil_lt_add_one hpos).le
    have H : (m:ℝ) ≤ (32/9)*(Real.log (2*D)+Real.log (1/δ))+1 :=
      HB.trans_eq (by rw [E])
    have K := mul_le_mul_of_nonneg_left Hδ (show 0≤ Real.log (2*D)/L by positivity)
    have R := mul_le_mul_of_nonneg_left Hδ (show 0≤ 1/L by positivity)
    rw [div_mul_cancel₀ _ hL.ne'] at K R
    unfold C
    nlinarith only [H,K,R]
  · have h := mul_le_mul_of_nonneg_left hb (show 0≤ D by linarith)
    change D*Real.exp (-(9/32)*(m:ℝ))≤ D*v at h
    convert h using 1
    unfold v
    field_simp [show D≠0 by linarith]
    <;> ring

end CondGeoVerif
end CGSource131

-- CGNativeLinear
section CGSource132

open MeasureTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

private instance cg_sampleLaw_probability {d : ℕ} (P : ProbabilityMeasure (Vec d × Bool)) (n : ℕ) :
    IsProbabilityMeasure (sampleLaw P n) := by
  unfold sampleLaw; infer_instance

theorem cg_coordFrame_stiefel {d k : ℕ} (h : k ≤ d) : coordFrame d k ∈ stiefel d k := by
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

theorem cg_projection_nonempty {k d : ℕ} {F : Set (Vec k → Bool)}
    (hF : F.Nonempty) (h : k ≤ d) : (projClass F d).Nonempty := by
  obtain ⟨f,hf⟩ := hF
  exact ⟨frameRule f (coordFrame d k),f,hf,coordFrame d k,cg_coordFrame_stiefel h,rfl⟩

set_option maxHeartbeats 1000000 in
/-- The unconditional third upper row of Theorem 3.1 in the native protocol encoding. -/
theorem cg_native_linear_upper {k : ℕ} (F : Set (Vec k → Bool)) (hFne : F.Nonempty)
    (hFm : ∀ f ∈ F, Measurable f) (hFtb : GaussTotallyBounded F) (η : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (F₀ : Finset (Vec k → Bool)), (↑F₀ : Set (Vec k → Bool)) ⊆ F ∧
        ∀ d : ℕ, k ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
          ∃ (Msg : Type) (V : OneMsgVerifier d Msg) (Hon : HonestProver d Msg),
            ProperIn V (↑F₀ : Set (Vec k → Bool)) ∧ OMSound V (projClass F d) ε δ ∧
            OMMassartComplete V Hon (projClass F d) η ε δ ∧
            (V.m : ℝ) ≤ C * (d + Real.log (1 / δ)) ∧
            (Hon.mP : ℝ) ≤ C * (d + Real.log (1 / δ)) := by
  classical
  obtain ⟨F₀,hF₀,hnet⟩ := hFtb (ε/4) (by linarith)
  obtain ⟨C,hC,hlearn⟩ := cg_linear_projection_learner F₀ hF₀ hFm hε hnet
  refine ⟨C,F₀,hF₀,?_⟩
  intro d hd δ hδ hδ'
  let H := projClass F d
  have hH : H.Nonempty := cg_projection_nonempty hFne hd
  obtain ⟨n,L,hn,hnB,hm,hjoint,hproper,herr⟩ := hlearn d hH δ hδ hδ'
  let U : ProbabilityMeasure Unit := ⟨Measure.dirac (), inferInstance⟩
  let V : OneMsgVerifier d Unit :=
    { m := n, Ω := Unit, coins := U, decide := fun _ xs _ => some (L xs),
      accept_meas := fun _ => measurable_const,
      pred_meas := fun _ => hjoint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd) }
  let Hon : HonestProver d Unit :=
    { mP := 0, Ω := Unit, coins := U, send := fun _ _ => () }
  have hP (P : ProbabilityMeasure (Vec d × Bool)) (hP : GaussMarginal (P : Measure (Vec d × Bool))) :
      sampleLaw P n {xs | opt (P : Measure (Vec d × Bool)) H + ε < risk (P : Measure (Vec d × Bool)) (L xs)}
        ≤ ENNReal.ofReal δ := by
    let Q : Measure (Vec d × Bool) := P
    let Bad : Set (Fin n → Vec d × Bool) :=
      {xs | opt Q H + ε < risk Q (L xs)}
    have hsub : Bad ⊆ {xs | ∃ h ∈ H, cgRisk Q h + ε < cgRisk Q (L xs)} := by
      intro xs hx
      by_contra! hno
      have hh : ∀ h ∈ H, risk Q (L xs) - ε ≤ risk Q h := by
        intro h hh
        have hle : cgRisk Q (L xs) ≤ cgRisk Q h + ε :=
          le_of_not_gt (fun hn => hno ⟨h,hh,hn⟩)
        change risk Q (L xs) ≤ risk Q h + ε at hle
        linarith
      letI : Nonempty H := ⟨⟨hH.choose,hH.choose_spec⟩⟩
      have hopt : risk Q (L xs) - ε ≤ opt Q H :=
        le_ciInf (fun h => hh h.val h.property)
      change opt Q H + ε < risk Q (L xs) at hx
      linarith
    have hreal : (sampleLaw P n).real Bad ≤ δ :=
      (measureReal_mono hsub (measure_ne_top (sampleLaw P n) _)).trans
        (herr Q P.prop hP)
    change sampleLaw P n Bad ≤ ENNReal.ofReal δ
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le).mpr hreal
  refine ⟨Unit,V,Hon,?_,?_,?_,hnB,?_⟩
  · intro msg xs ω f hh
    have heq : L xs = f := Option.some.inj hh
    obtain ⟨g,hg,W,hW,hgW⟩ := hproper xs
    exact ⟨g,hg,W,hW,heq.symm.trans hgW⟩
  · intro P hG msg
    let Bad : Set (Fin n → Vec d × Bool) :=
      {xs | opt (P : Measure (Vec d × Bool)) H + ε < risk (P : Measure (Vec d × Bool)) (L xs)}
    have hb : {sω : (Fin n → Vec d × Bool) × Unit |
        ∃ h, some (L sω.1) = some h ∧ risk (P : Measure (Vec d × Bool)) h > opt (P : Measure (Vec d × Bool)) H + ε} =
        Bad ×ˢ (univ : Set Unit) := by
      ext sω
      simp [Bad]
    change ((sampleLaw P n).prod (U : Measure Unit)) _ ≤ _
    rw [hb, Measure.prod_prod, measure_univ, mul_one]
    exact hP P hG
  · refine ⟨⟨measurable_const,?_⟩,?_⟩
    · exact hjoint.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    · intro P hG hstar hstarH hM
      let Bad : Set (Fin n → Vec d × Bool) :=
        {xs | opt (P : Measure (Vec d × Bool)) H + ε < risk (P : Measure (Vec d × Bool)) (L xs)}
      have hb : {x : ((Fin 0 → Vec d × Bool) × Unit) × ((Fin n → Vec d × Bool) × Unit) |
          ¬ ∃ h, some (L x.2.1) = some h ∧ risk (P : Measure (Vec d × Bool)) h ≤ opt (P : Measure (Vec d × Bool)) H + ε} =
          (univ : Set ((Fin 0 → Vec d × Bool) × Unit)) ×ˢ (Bad ×ˢ (univ : Set Unit)) := by
        ext x
        simp [Bad, not_le]
      change (((sampleLaw P 0).prod (U : Measure Unit)).prod ((sampleLaw P n).prod (U : Measure Unit))) _ ≤ _
      rw [hb, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
      exact hP P hG
  · have hh : 1 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by linarith)
    simpa [Hon] using mul_nonneg hC.le
      (add_nonneg (Nat.cast_nonneg (α := ℝ) d) (Real.log_nonneg hh))

end CondGeoVerif

end CGSource132

-- CGNativeSquareRootUpper
section CGSource133

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace CondGeoVerif

set_option maxHeartbeats 2400000 in
theorem cg_protocol_square_root_upper {k : ℕ} (hk : 1≤ k) :
    ∃ CK : ℝ, ∀ F : Set (Vec k→Bool), F.Nonempty → (∀ f∈F,Measurable f) →
      GaussTotallyBounded F → ∀ η : ℝ, 0< η → η< 1/2 → ∀ ε : ℝ, 0< ε → ε< 1 →
      (∀ f∈F, ∀ g∈F, ∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A → Jprog 1 f g A η≤ 0) →
      ∃ (C : ℝ) (F₀ : Finset (Vec k→Bool)) (N : ℕ), (↑F₀ : Set _) ⊆ F ∧
        (N:ℝ)≤ k+CK/ε^2 ∧ ∀ d : ℕ, k≤ d → ∀ δ : ℝ, 0< δ → δ≤ 1/4 →
          ∃ (V : OneMsgVerifier d ((Vec k→Bool) × FrameMsg d N))
            (Hon : HonestProver d ((Vec k→Bool) × FrameMsg d N)),
            ProperIn V (↑F₀ : Set (Vec k→Bool)) ∧ ChecksFrame V Prod.snd ∧
            OMSound V (projClass F d) ε δ ∧ OMMassartComplete V Hon (projClass F d) η ε δ ∧
            (V.m:ℝ)≤ C*Real.sqrt d*Real.log (1/δ) ∧ (Hon.mP:ℝ)≤ C*(d+Real.log (1/δ)) := by
  classical
  -- The cap in the native statement is selected before all tolerances and the rule family.
  let CK := 16*(128*(k:ℝ))^2+1
  refine ⟨CK,?_⟩
  intro F hFne hF hTot η h0 h1 ε he he1 hJ
  let c := Real.sqrt (k:ℝ)
  let t := ε/(8*c)
  let ξ := t/(16*c)
  let L : ℕ := ⌊16/ξ^2⌋₊+1
  let N := k+L
  let a := ε/8
  let z := t/8
  let ρ := ε/4
  let σ := ε/4
  have hc : 1≤ c := by
    have H : (1:ℝ)≤ k := by exact_mod_cast hk
    simpa [c] using Real.sqrt_le_sqrt H
  have hcpos : 0< c := by linarith
  have ht : 0< t := by unfold t; positivity
  have hξ : 0< ξ := by unfold ξ; positivity
  have ha : 0< a := by unfold a; positivity
  have hz : 0< z := by unfold z; positivity
  have hσ : 0< σ := by unfold σ; positivity
  have hξ16 : ξ≤ t/16 := by
    unfold ξ
    exact div_le_div_of_nonneg_left ht.le (by norm_num) (by linarith)
  have hzξ : z+ξ≤ t/4 := by unfold z; linarith
  have hae : a/2≤ ε := by unfold a; linarith
  have hrate (r : ℕ) (hr : 0< r) (hrk : r≤ k) : ξ≤ z/Real.sqrt r-ξ := by
    have hs : 0< Real.sqrt (r:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hr)
    have hsc : Real.sqrt (r:ℝ)≤ c := Real.sqrt_le_sqrt (by exact_mod_cast hrk)
    have H := div_le_div_of_nonneg_left hz.le hs hsc
    have E : z/c=2*ξ := by unfold ξ z; field_simp [hcpos.ne'] <;> ring
    rw [E] at H
    linarith
  have hL : 16<(L:ℝ)*ξ^2 := (div_lt_iff₀ (sq_pos_of_pos hξ)).mp (by
    unfold L
    push_cast
    exact Nat.lt_floor_add_one _)
  have HN : (N:ℝ)≤ k+CK/ε^2 := by
    have H : (L:ℝ)≤ 16/ξ^2+1 := by
      unfold L
      push_cast
      have HF : (⌊16/ξ^2⌋₊:ℝ)≤ 16/ξ^2 := Nat.floor_le (by positivity)
      linarith only [HF]
    have hc2 : c^2=(k:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hxe : ξ=ε/(128*(k:ℝ)) := by
      unfold ξ t
      rw [← hc2]
      field_simp [hcpos.ne']
      <;> ring
    rw [hxe] at H
    unfold N
    push_cast
    suffices (L:ℝ)≤ CK/ε^2 by linarith
    refine H.trans ?_
    unfold CK
    have he2 : 0< ε^2 := sq_pos_of_pos he
    rw [div_pow,div_div_eq_mul_div]
    apply (le_div_iff₀ he2).mpr
    have E : (16*(128*(k:ℝ))^2/ε^2+1)*ε^2 =
        16*(128*(k:ℝ))^2+ε^2 := by field_simp [he.ne']
    rw [E]
    linarith only [pow_le_pow_left₀ he.le he1.le 2,show (1:ℝ)^2=1 by norm_num]
  have hgap : 2*a+2*Real.sqrt k*t+ρ+σ≤ ε := by
    have E : 2*c*t=ε/4 := by unfold t; field_simp [hcpos.ne'] <;> ring
    change 2*a+2*c*t+ρ+σ≤ ε
    rw [E]
    unfold a ρ σ
    linarith
  let e := (1-2*η)*(a/2)
  have epos : 0< e := mul_pos (by linarith) (by positivity)
  obtain ⟨F₀,hF₀,hcover⟩ := hTot (e/4) (by positivity)
  have hnear : ∀ f∈F,∃ g∈F₀,cgDisagreement f g≤ e/4 := hcover
  have hrad : ∀ f∈F,∃ g∈F₀,cgDisagreement f g≤ ρ := by
    intro f hf
    obtain ⟨g,hg,H⟩ := hnear f hf
    have E : e/4≤ ρ := by unfold e a ρ; nlinarith only [mul_nonneg h0.le he.le,he.le]
    exact ⟨g,hg,H.trans E⟩
  have fne : F₀.Nonempty := by
    obtain ⟨f,hf⟩ := hFne
    obtain ⟨g,hg,_⟩ := hnear f hf
    exact ⟨g,hg⟩
  let hF0m (f : Vec k→Bool) (hf : f∈F₀) := hF f (hF₀ hf)
  obtain ⟨D,hD,Book⟩ := cg_protocol_probe_book_exists F₀ fne hF0m hσ N
  obtain ⟨CV,hCV,Block⟩ := cg_protocol_matrix_scalar_block_budget k (B:=4) (by norm_num) ha ht
  obtain ⟨CR,hCR,Repeat⟩ := cg_protocol_repeat_count_budget hD
  obtain ⟨CP,hCP,Learn⟩ := cg_protocol_initial_massart_frame F₀ hF₀ hF h0 h1
    (show 0< a/2 by positivity) hnear
  let scale := (4:ℝ)*(F₀.card:ℝ)*(L+1)
  have sc : 1≤ scale := by
    have H : (1:ℝ)≤ F₀.card := by exact_mod_cast fne.card_pos
    have H' : (1:ℝ)≤(L:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) L]
    unfold scale
    have X := mul_le_mul H H' (by norm_num : (0:ℝ)≤ 1) (by positivity : 0≤(F₀.card:ℝ))
    nlinarith only [X]
  have dh : 1≤ scale*D := by simpa using
    (mul_le_mul sc hD (by norm_num : (0:ℝ)≤ 1) (by linarith : 0≤ scale))
  obtain ⟨CF,hCF,Fit⟩ := cg_protocol_matrix_fit_budget k (B:=4) (ξ:=ξ) (T:=scale*D)
    (by norm_num) hξ dh
  let C := CV*CR+2*CP+(L:ℝ)*CF
  refine ⟨C,F₀,N,hF₀,HN,?_⟩
  intro d hd δ hδ hδ'
  let T := min L (d-k)
  have hTd : k+T≤ d := by dsimp [T]; have := min_le_right L (d-k); omega
  have hTN : k+T≤ N := by dsimp [T,N]; have := min_le_left L (d-k); omega
  have hTcap : k+T=d ∨ 16<(T:ℝ)*ξ^2 := by
    by_cases H : L≤ d-k
    · right
      simpa only [T,min_eq_left H] using hL
    · left
      dsimp [T]
      rw [min_eq_right (by omega : d-k≤ L)]
      omega
  let K := Classical.choice (Book d)
  obtain ⟨n,hn,hnc,hnS,hnV⟩ := Block d (by omega)
  obtain ⟨l,hl,hlc,hVR⟩ := Repeat δ hδ hδ'
  obtain ⟨q,hq,hqc,hFit⟩ := Fit d δ hδ hδ'
  have δ0 : 0< δ/4 := by positivity
  have δsmall : δ/4≤ 1/4 := by linarith
  obtain ⟨n₀,initial,hn₀,hn₀c,hinitial⟩ := Learn d (cg_projection_nonempty hFne hd) (δ/4) δ0 δsmall
  let α := ENNReal.ofReal (δ/4)
  let β := ENNReal.ofReal (δ/scale)
  let θ := ENNReal.ofReal (δ/2)
  have hFit' (j : ℕ) (hj : j< T) :
      ENNReal.ofReal (D*(2*5^(d*cgFitRank k d j)*Real.exp (-((q:ℝ)*ξ^2)/(64*4^2))))≤ β := by
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by linarith : 0< scale)).mpr
    have H0 := hFit (cgFitRank k d j) (min_le_left _ _)
    simpa only [mul_assoc, mul_comm, mul_left_comm, neg_div] using H0
  have Hb : (α+(F₀.card:ℝ≥0∞)*((T:ℝ≥0∞)*β))+θ≤ ENNReal.ofReal δ := by
    have fc : (1:ℝ)≤ F₀.card := by exact_mod_cast fne.card_pos
    have tL : (T:ℝ)≤ L := by exact_mod_cast min_le_left L (d-k)
    have scalep : 0< scale := by linarith
    have realB : δ/4+(F₀.card:ℝ)*((T:ℝ)*(δ/scale))+δ/2≤ δ := by
      have H : (F₀.card:ℝ)*((T:ℝ)*(δ/scale))≤ δ/4 := by
        apply (le_div_iff₀ (by norm_num : (0:ℝ)< 4)).mpr
        have K := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tL
          (show 0≤ δ/scale by positivity)) (show 0≤(F₀.card:ℝ) by positivity)
        refine (mul_le_mul_of_nonneg_right K (by norm_num : (0:ℝ)≤ 4)).trans ?_
        have E : (F₀.card:ℝ)*((L:ℝ)*(δ/scale))*4 =
            (4*(F₀.card:ℝ)*(L:ℝ)*δ)/scale := by ring
        rw [E]
        apply (div_le_iff₀ scalep).mpr
        unfold scale
        nlinarith only [mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) F₀.card)]
      linarith only [H]
    unfold α β θ
    simpa only [ENNReal.ofReal_add (by positivity : 0≤ δ/4)
        (by positivity : 0≤(F₀.card:ℝ)*((T:ℝ)*(δ/scale))),
      ENNReal.ofReal_add (by positivity : 0≤ δ/4+(F₀.card:ℝ)*((T:ℝ)*(δ/scale)))
        (by positivity : 0≤ δ/2),ENNReal.ofReal_mul (Nat.cast_nonneg (α:=ℝ) F₀.card),
      ENNReal.ofReal_mul (Nat.cast_nonneg (α:=ℝ) T),ENNReal.ofReal_natCast] using
      ENNReal.ofReal_le_ofReal realB
  have hVR' : Real.exp (-(9/32)*(l:ℝ))≤ δ := by
    have H := mul_le_mul_of_nonneg_right hD (Real.exp_pos (-(9/32)*(l:ℝ))).le
    linarith only [H,hVR,hδ]
  have hra (j : ℕ) (hj : j< T) : ξ≤ z/Real.sqrt (cgFitRank k d j)-ξ :=
    hrate _ (cg_protocol_fit_rank_pos hk hTd hj) (min_le_left _ _)
  obtain ⟨Hon,hHon,hComplete⟩ := cg_protocol_square_verifier_complete (n:=n) (l:=l) (q:=q)
    hk hTd hTN hF hF₀ K h0 h1 a t z ξ ε δ ha ht hz hξ hae hzξ hra hTcap hn hl hnS hnV
    α β θ hFit' (ENNReal.ofReal_le_ofReal hVR) Hb initial hinitial
  let V := cgSquareVerifier (n:=n) (l:=l) hF0m K h0 h1 a t
  obtain ⟨hproper,hchecks⟩ := cg_protocol_square_verifier_proper (n:=n) (l:=l) hF0m K h0 h1 a t
  have hSound := cg_protocol_square_verifier_sound hk hF hF₀ K h0 h1 hJ
    a t ρ ε δ ha ht hrad hgap hn hl hnS hnV hVR'
  refine ⟨V,Hon,hproper,hchecks,hSound,hComplete,?_,?_⟩
  · have hLg : 0≤ Real.log (1/δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
    change ((l*n:ℕ):ℝ)≤ C*Real.sqrt d*Real.log (1/δ)
    push_cast
    have H := mul_le_mul hlc hnc (by positivity : 0≤(n:ℝ))
      (mul_nonneg hCR.le hLg)
    calc
      _ ≤ CR*Real.log (1/δ)*(CV*Real.sqrt d) := H
      _ = (CV*CR)*Real.sqrt d*Real.log (1/δ) := by ring
      _ ≤ _ := by
        have H' : CV*CR≤ C := by
          unfold C
          linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) hCF.le]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right H' (Real.sqrt_nonneg _)) hLg
  · have hLg : Real.log 4≤ Real.log (1/δ) := Real.log_le_log (by norm_num)
      ((le_div_iff₀ hδ).mpr (by linarith))
    have hLog : Real.log (1/(δ/4))≤ 2*Real.log (1/δ) := by
      have E : 1/(δ/4)=(4:ℝ)*(1/δ) := by ring
      rw [E,Real.log_mul (by norm_num) (by positivity)]
      linarith
    have hI : (n₀:ℝ)≤(2*CP)*((d:ℝ)+Real.log (1/δ)) := by
      have H0 : (d:ℝ)+Real.log (1/(δ/4))≤(d:ℝ)+2*Real.log (1/δ) := by linarith
      have H := mul_le_mul_of_nonneg_left H0 hCP.le
      nlinarith only [hn₀c,H,mul_nonneg hCP.le (Nat.cast_nonneg (α:=ℝ) d)]
    have hQa : (q:ℝ)*(T:ℝ)≤(L:ℝ)*CF*((d:ℝ)+Real.log (1/δ)) := by
      have tL : (T:ℝ)≤ L := by exact_mod_cast min_le_left L (d-k)
      have H := mul_le_mul hqc tL (by positivity : 0≤(T:ℝ)) (by
        have H : 0≤ Real.log (1/δ) := (Real.log_nonneg (by norm_num : (1:ℝ)≤ 4)).trans hLg
        positivity)
      exact H.trans_eq (by ring)
    rw [hHon,cg_protocol_history_size]
    push_cast
    have H0 : 0≤(CV*CR)*((d:ℝ)+Real.log (1/δ)) := by
      have H : 0≤ Real.log (1/δ) := (Real.log_nonneg (by norm_num : (1:ℝ)≤ 4)).trans hLg
      positivity
    unfold C
    nlinarith only [hI,hQa,H0]

end CondGeoVerif
end CGSource133

-- CGConstantGeometry
section CGSource134

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_protocol_feature_event {d k : ℕ} (P : Measure (Vec d × Bool))
    (hP : GaussMarginal P) (U V : Matrix (Fin d) (Fin k) ℝ)
    (hU : U ∈ stiefel d k) (hV : V ∈ stiefel d k)
    (S : Set (Vec k × Vec k)) (hS : MeasurableSet S) :
    P.real {p | (matVec Uᵀ p.1, matVec Vᵀ p.1) ∈ S} = (corrPair (Uᵀ*V)).real S := by
  let φ (x : Vec d) := (matVec Uᵀ x,matVec Vᵀ x)
  have hφ : Measurable φ := (cg_matVec_continuous Uᵀ).measurable.prodMk
    (cg_matVec_continuous Vᵀ).measurable
  change P.real (Prod.fst ⁻¹' (φ ⁻¹' S)) = _
  unfold Measure.real
  rw [← Measure.map_apply measurable_fst (hS.preimage hφ),hP,
    ← Measure.map_apply hφ hS,cg_frame_pair_map U V hU hV]

theorem cg_constant_canonical_event {d k : ℕ} (P : Measure (Vec d × Bool))
    (hP : GaussMarginal P) (U V : Matrix (Fin d) (Fin k) ℝ)
    (hU : U ∈ stiefel d k) (hV : V ∈ stiefel d k)
    (S : Set (Vec k × Vec k)) (hS : MeasurableSet S) :
    P.real {p | (matVec Uᵀ p.1, matVec Vᵀ p.1) ∈ S} =
      (gauss (k+k)).real {x | (splitU x, matVec (cgHiddenFrame (Uᵀ*V) 1)ᵀ x) ∈ S} := by
  let A := Uᵀ * V
  let V' := cgHiddenFrame A (1 : Matrix (Fin k) (Fin k) ℝ)
  let U' := coordFrame (k+k) k
  have hI : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ stiefel k k := by
    change (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1 = 1
    simp
  have hU' : U' ∈ stiefel (k+k) k := cg_corr_coord_stiefel (Nat.le_add_right k k)
  have hV' : V' ∈ stiefel (k+k) k := cg_hiddenFrame_stiefel (cg_frame_cross_contraction U V hU hV) hI
  have H := cg_frame_pair_map U' V' hU' hV'
  have H' : U'ᵀ * V' = A := cg_canonical_frame_cross A
  have hf : Measurable (fun x : Vec (k+k) => (matVec U'ᵀ x,matVec V'ᵀ x)) :=
    (cg_matVec_continuous U'ᵀ).measurable.prodMk (cg_matVec_continuous V'ᵀ).measurable
  rw [cg_protocol_feature_event P hP U V hU hV S hS]
  change (corrPair A).real S = (gauss (k+k)).real ((fun x => (matVec U'ᵀ x,matVec V'ᵀ x)) ⁻¹' S)
  rw [← H', ← H]
  exact congrArg ENNReal.toReal (Measure.map_apply hf hS)

end CondGeoVerif
end CGSource134

-- CGConstantBenchmark
section CGSource135

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_protocol_real_prod_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Measure X) (N : Measure Y) [IsProbabilityMeasure N]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    (M.prod N).real E = ∫ x, N.real (Prod.mk x ⁻¹' E) ∂M := by
  unfold Measure.real
  rw [Measure.prod_apply hE]
  exact (integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
    (Filter.Eventually.of_forall (fun _ => measure_lt_top _ _))).symm

set_option maxHeartbeats 850000 in
theorem cg_protocol_mass_benchmark {k : ℕ} {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g) (A : Matrix (Fin k) (Fin k) ℝ) :
    let E : Set (Vec k × Vec k) := {p | Dfga f g A p.1 p.2 = true}
    let T : Set (Vec k) := {u | η ≤ (gauss k).real (Prod.mk u ⁻¹' E)}
    let μ := gauss k
    MeasurableSet T ∧
      2 * (η * μ.real T + (μ.prod μ).real (E \ (Prod.fst ⁻¹' T))) - (μ.prod μ).real E =
        Jprog 0 f g A η := by
  classical
  intro E T μ
  have hD := cg_Dfga_joint f g hf hg A
  have hE : MeasurableSet E := hD (measurableSet_singleton true)
  let p u := μ.real (Prod.mk u ⁻¹' E)
  have hp : Measurable p := ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hE)
  have hT : MeasurableSet T := measurableSet_le measurable_const hp
  refine ⟨hT,?_⟩
  let a := T.indicator (fun _ => η)
  let b := Tᶜ.indicator p
  have ha : Integrable a μ := (integrable_const η).indicator hT
  have hi : Integrable p μ := cg_bounded_alloc_integrable hp (fun _ => ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩)
  have hb : Integrable b μ := hi.indicator hT.compl
  have Ha : (∫ u, a u ∂μ) = η * μ.real T := by
    unfold a
    rw [integral_indicator hT,setIntegral_const,smul_eq_mul,mul_comm]
  have Hb : (μ.prod μ).real (E \ Prod.fst ⁻¹' T) = ∫ u, b u ∂μ := by
    rw [cg_protocol_real_prod_sections μ μ (hE.diff (measurable_fst hT))]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ T
    · have heq : Prod.mk x ⁻¹' (E \ Prod.fst ⁻¹' T) = ∅ := by ext z; simp [hx]
      simp [heq,b,hx]
    · have heq : Prod.mk x ⁻¹' (E \ Prod.fst ⁻¹' T) = Prod.mk x ⁻¹' E := by ext z; simp [hx]
      simp [heq,b,hx,p]
  have W (u : Vec k) : min η (p u) = a u+b u := by
    by_cases hu : u ∈ T
    · exact (min_eq_left hu).trans (by simp [a,b,hu])
    · exact (min_eq_right (le_of_not_ge hu)).trans (by simp [a,b,hu])
  have H (u : Vec k) : Mprog 0 η (Dfga f g A u) = a u+b u := by
    have hpair : Measurable (fun z : Vec k => (u,z)) := measurable_const.prodMk measurable_id
    have hu : Measurable (Dfga f g A u) := hD.comp hpair
    rw [cg_mass_allocation_value h0 h1 hu]
    exact W u
  unfold Jprog
  simp_rw [H]
  let c (u : Vec k) := 2 * (a u+b u)
  have hc : Integrable c μ := (ha.add hb).const_mul 2
  have HC : (∫ u, c u - p u ∂μ) = (∫ u, c u ∂μ) - ∫ u, p u ∂μ :=
    integral_sub hc hi
  have Hc : (∫ u, c u ∂μ) = 2 * ((∫ u, a u ∂μ) + ∫ u, b u ∂μ) := by
    change (∫ u, 2 * (a+b) u ∂μ) = _
    rw [integral_const_mul]
    congr 1
    exact integral_add ha hb
  change _ = ∫ u, c u - p u ∂μ
  rw [HC,Hc,Ha,← Hb,cg_protocol_real_prod_sections μ μ hE]

end CondGeoVerif
end CGSource135

-- CGConstantSegment
section CGSource136

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_protocol_canonical_split_value {k : ℕ} (f g : Vec k → Bool)
    (A : Matrix (Fin k) (Fin k) ℝ) (x : Vec (k+k)) :
    f (splitU x) ≠ g (matVec (cgHiddenFrame A 1)ᵀ x) ↔
      Dfga f g A (splitU x) (splitZ x) = true := by
  have H := cg_hiddenFrame_value A (1 : Matrix (Fin k) (Fin k) ℝ) x
  have K : matVec (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ (splitZ x) = splitZ x := by
    simp [matVec]
  rw [K] at H
  rw [← H]
  simp [Dfga,ne_comm]

theorem cg_protocol_const_canonical_segment {k : ℕ} (f g : Vec k → Bool)
    (hf : Measurable f) (hg : Measurable g)
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Set (Vec k)) (hB : MeasurableSet B) :
    (gauss (k+k)).real {x | f (splitU x) ≠ g (matVec (cgHiddenFrame A 1)ᵀ x) ∧ splitU x ∈ B} =
      ((gauss k).prod (gauss k)).real {p | Dfga f g A p.1 p.2 = true ∧ p.1 ∈ B} := by
  let S : Set (Vec k × Vec k) := {p | Dfga f g A p.1 p.2 = true ∧ p.1 ∈ B}
  have hS : MeasurableSet S := ((cg_Dfga_joint f g hf hg A) (measurableSet_singleton true)).inter
    (measurable_fst hB)
  let Φ (x : Vec (k+k)) := (splitU x,splitZ x)
  have hΦ : Measurable Φ := cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  have H : {x : Vec (k+k) | f (splitU x) ≠ g (matVec (cgHiddenFrame A 1)ᵀ x) ∧ splitU x ∈ B} =
      Φ ⁻¹' S := by
    ext x
    change (_ ∧ _) ↔ (Dfga f g A (splitU x) (splitZ x) = true ∧ _)
    rw [cg_protocol_canonical_split_value]
  change ((gauss (k+k)).real _) = ((gauss k).prod (gauss k)).real S
  unfold Measure.real
  rw [H,← Measure.map_apply hΦ hS,cg_gauss_split_blocks]


end CondGeoVerif
end CGSource136

-- CGConstantWitness
section CGSource137

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

noncomputable def cg_constWitness {k : ℕ} (f g : Vec k → Bool)
    (A : Matrix (Fin k) (Fin k) ℝ) (η : ℝ) : Set (Vec k) :=
  {u | η ≤ (gauss k).real {v | Dfga f g A u v = true}}

theorem cg_protocol_section_event {d k : ℕ} (P : Measure (Vec d × Bool))
    (hP : GaussMarginal P) (U V : Matrix (Fin d) (Fin k) ℝ)
    (hU : U ∈ stiefel d k) (hV : V ∈ stiefel d k)
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g)
    (B : Set (Vec k)) (hB : MeasurableSet B) :
    P.real {p | frameRule f U p.1 ≠ frameRule g V p.1 ∧ matVec Uᵀ p.1 ∈ B} =
      ((gauss k).prod (gauss k)).real {p | Dfga f g (Uᵀ*V) p.1 p.2 = true ∧ p.1 ∈ B} := by
  let S : Set (Vec k × Vec k) := {p | f p.1 ≠ g p.2 ∧ p.1 ∈ B}
  have hS : MeasurableSet S := (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd)).compl.inter
    (measurable_fst hB)
  exact (cg_constant_canonical_event P hP U V hU hV S hS).trans
    (cg_protocol_const_canonical_segment f g hf hg (Uᵀ*V) B hB)

theorem cg_protocol_anchor_event {d k : ℕ} (P : Measure (Vec d × Bool))
    (hP : GaussMarginal P) (U : Matrix (Fin d) (Fin k) ℝ) (hU : U ∈ stiefel d k)
    {B : Set (Vec k)} (hB : MeasurableSet B) :
    P.real (Prod.fst ⁻¹' (matVec Uᵀ ⁻¹' B)) = (gauss k).real B := by
  have H := (cg_matVec_continuous Uᵀ).measurable
  rw [cg_protocol_param_disagreement_real P hP (hB.preimage H)]
  unfold Measure.real
  rw [← Measure.map_apply H hB,cg_gauss_frame_map hU]

set_option maxHeartbeats 850000 in
theorem cg_protocol_exact_witness {d k : ℕ} (P : Measure (Vec d × Bool))
    (hP : GaussMarginal P) (U V : Matrix (Fin d) (Fin k) ℝ)
    (hU : U ∈ stiefel d k) (hV : V ∈ stiefel d k)
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g)
    {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    let T := matVec Uᵀ ⁻¹' cg_constWitness f g (Uᵀ*V) η
    let E : Set (Vec d × Bool) := {p | frameRule f U p.1 ≠ frameRule g V p.1}
    MeasurableSet T ∧
      2 * (η * P.real (Prod.fst ⁻¹' T) + P.real (E \ (Prod.fst ⁻¹' T))) - P.real E =
        Jprog 0 f g (Uᵀ*V) η := by
  intro T E
  let A := Uᵀ * V
  let B := cg_constWitness f g A η
  let D : Set (Vec k × Vec k) := {p | Dfga f g A p.1 p.2 = true}
  obtain ⟨hb,H⟩ := cg_protocol_mass_benchmark h0 h1 f g hf hg A
  change MeasurableSet B at hb
  change 2 * (η * (gauss k).real B + ((gauss k).prod (gauss k)).real (D \ Prod.fst ⁻¹' B)) -
    ((gauss k).prod (gauss k)).real D = _ at H
  have HT : P.real (Prod.fst ⁻¹' T) = (gauss k).real B := cg_protocol_anchor_event P hP U hU hb
  have HE : P.real E = ((gauss k).prod (gauss k)).real D := by
    simpa [E,D,A] using cg_protocol_section_event P hP U V hU hV f g hf hg Set.univ MeasurableSet.univ
  have HET : P.real (E \ Prod.fst ⁻¹' T) =
      ((gauss k).prod (gauss k)).real (D \ Prod.fst ⁻¹' B) :=
    cg_protocol_section_event P hP U V hU hV f g hf hg Bᶜ hb.compl
  refine ⟨hb.preimage (cg_matVec_continuous Uᵀ).measurable,?_⟩
  rw [HT,HE,HET]
  exact H

end CondGeoVerif
end CGSource137

-- CGConstantComparison
section CGSource138

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

noncomputable def cg_screenBenchmark {d : ℕ} (P : Measure (Vec d × Bool))
    (base other : Vec d → Bool) (T : Set (Vec d)) (η : ℝ) : ℝ :=
  2 * (η * P.real (Prod.fst ⁻¹' T) + P.real {x | base x.1 ≠ other x.1 ∧ x.1 ∉ T}) -
    P.real {x | base x.1 ≠ other x.1}

theorem cg_screen_bench_eq_of_cross {d d' k : ℕ}
    (P : Measure (Vec d × Bool)) (P' : Measure (Vec d' × Bool))
    (hP : GaussMarginal P) (hP' : GaussMarginal P')
    (U V : Matrix (Fin d) (Fin k) ℝ) (U' V' : Matrix (Fin d') (Fin k) ℝ)
    (hU : U ∈ stiefel d k) (hV : V ∈ stiefel d k) (hU' : U' ∈ stiefel d' k) (hV' : V' ∈ stiefel d' k)
    (hcross : Uᵀ * V = U'ᵀ * V')
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g)
    {B : Set (Vec k)} (hB : MeasurableSet B) (η : ℝ) :
    cg_screenBenchmark P (frameRule f U) (frameRule g V) (matVec Uᵀ ⁻¹' B) η =
      cg_screenBenchmark P' (frameRule f U') (frameRule g V') (matVec U'ᵀ ⁻¹' B) η := by
  unfold cg_screenBenchmark
  rw [cg_protocol_anchor_event P hP U hU hB,
      cg_protocol_anchor_event P' hP' U' hU' hB]
  rw [show P.real {x | frameRule f U x.1 ≠ frameRule g V x.1 ∧ x.1 ∉ matVec Uᵀ ⁻¹' B} =
        ((gauss k).prod (gauss k)).real {p | Dfga f g (Uᵀ*V) p.1 p.2 = true ∧ p.1 ∈ Bᶜ}
        from cg_protocol_section_event P hP U V hU hV f g hf hg Bᶜ hB.compl,
      show P'.real {x | frameRule f U' x.1 ≠ frameRule g V' x.1 ∧ x.1 ∉ matVec U'ᵀ ⁻¹' B} =
        ((gauss k).prod (gauss k)).real {p | Dfga f g (U'ᵀ*V') p.1 p.2 = true ∧ p.1 ∈ Bᶜ}
        from cg_protocol_section_event P' hP' U' V' hU' hV' f g hf hg Bᶜ hB.compl]
  have HE (R : Measure (Vec d × Bool)) (hR : GaussMarginal R) :
      R.real {x | frameRule f U x.1 ≠ frameRule g V x.1} =
        ((gauss k).prod (gauss k)).real {p | Dfga f g (Uᵀ*V) p.1 p.2 = true} := by
    simpa using cg_protocol_section_event R hR U V hU hV f g hf hg Set.univ MeasurableSet.univ
  have HE' : P'.real {x | frameRule f U' x.1 ≠ frameRule g V' x.1} =
        ((gauss k).prod (gauss k)).real {p | Dfga f g (U'ᵀ*V') p.1 p.2 = true} := by
    simpa using cg_protocol_section_event P' hP' U' V' hU' hV' f g hf hg Set.univ MeasurableSet.univ
  rw [HE P hP,HE',hcross]

theorem cg_screen_bench_robust {d : ℕ} (P : Measure (Vec d × Bool)) [IsProbabilityMeasure P]
    (hP : GaussMarginal P) (b f g : Vec d → Bool)
    (hb : Measurable b) (hf : Measurable f) (hg : Measurable g)
    {T : Set (Vec d)} (hT : MeasurableSet T) (η : ℝ) :
    cg_screenBenchmark P b f T η ≤ cg_screenBenchmark P b g T η +
      (gauss d).real {x | f x ≠ g x} := by
  let E : Set (Vec d × Bool) := {x | b x.1 ≠ f x.1}
  let F : Set (Vec d × Bool) := {x | b x.1 ≠ g x.1}
  have hE : MeasurableSet E := (measurableSet_eq_fun (hb.comp measurable_fst) (hf.comp measurable_fst)).compl
  have hF : MeasurableSet F := (measurableSet_eq_fun (hb.comp measurable_fst) (hg.comp measurable_fst)).compl
  have H := cg_constant_benchmark_robust P hE hF (measurable_fst hT) (η := η)
  have he : (E \ F) ∪ (F \ E) ⊆ Prod.fst ⁻¹' {x | f x ≠ g x} := by
    intro x hx h
    have eq : x ∈ E ↔ x ∈ F := by change (b x.1 ≠ f x.1) ↔ (b x.1 ≠ g x.1); rw [h]
    exact hx.elim (fun h => h.2 (eq.mp h.1)) (fun h => h.2 (eq.mpr h.1))
  have HE := measureReal_mono (μ := P) he
  have hD : MeasurableSet {x | f x ≠ g x} := (measurableSet_eq_fun hf hg).compl
  rw [cg_protocol_param_disagreement_real P hP hD] at HE
  exact H.trans (add_le_add_right HE _)

end CondGeoVerif
end CGSource138

-- CGConstantFiniteWitness
section CGSource139

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

set_option maxHeartbeats 850000 in
theorem cg_protocol_finite_witnesses {k : ℕ} (F : Set (Vec k → Bool))
    (hF : ∀ f ∈ F, Measurable f) {η ρ : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (env : ∀ f ∈ F, ∀ g ∈ F, ∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A → Jprog 0 f g A η ≤ 0)
    (N : Finset (Vec (k+k) → Bool)) (hN : (↑N : Set _) ⊆ projClass F (k+k))
    (hcover : ∀ h ∈ projClass F (k+k), ∃ g ∈ N, cgDisagreement h g ≤ ρ)
    (f : Vec k → Bool) (hf : f ∈ F) :
    ∃ B : Finset (Set (Vec k)), (∀ b ∈ B, MeasurableSet b) ∧ B.card ≤ N.card ∧
      ∀ {d : ℕ} (P : Measure (Vec d × Bool)) [IsProbabilityMeasure P], GaussMarginal P →
        ∀ (U : Matrix (Fin d) (Fin k) ℝ), U ∈ stiefel d k →
        ∀ g ∈ projClass F d, ∃ b ∈ B,
          cg_screenBenchmark P (frameRule f U) g (matVec Uᵀ ⁻¹' b) η ≤ ρ := by
  classical
  have hex (p : N) : ∃ g ∈ F, ∃ V ∈ stiefel (k+k) k, p.val = frameRule g V :=
    hN p.property
  choose g hg V hV hEq using hex
  let U₀ := coordFrame (k+k) k
  have hU₀ : U₀ ∈ stiefel (k+k) k := cg_corr_coord_stiefel (Nat.le_add_right k k)
  let S (p : N) := cg_constWitness f (g p) (U₀ᵀ * V p) η
  let T := N.attach.image S
  have hP0base := cg_buildLabelLaw_law (d := k+k) (fun _ => true) measurable_const
    (fun _ => 0) measurable_const (fun _ => ⟨le_rfl, zero_le_one⟩)
  let P₀ := cg_labelProbability (d := k+k) (fun _ => true) measurable_const
    (fun _ => 0) measurable_const (fun _ => ⟨le_rfl, zero_le_one⟩)
  have hP₀ : GaussMarginal (P₀ : Measure (Vec (k+k) × Bool)) := hP0base.1
  have hP0m : IsProbabilityMeasure (P₀ : Measure (Vec (k+k) × Bool)) := P₀.prop
  have hS (p : N) : MeasurableSet (S p) := (cg_protocol_mass_benchmark h0 h1 f (g p)
    (hF f hf) (hF (g p) (hg p)) (U₀ᵀ*V p)).1
  refine ⟨T,?_,(Finset.card_image_le.trans (by simp)),?_⟩
  · intro b hb
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
    exact hS p
  intro d P _ hP U hU h hh
  obtain ⟨g',hg',W,hW,rfl⟩ := hh
  let A := Uᵀ * W
  let W₀ := cgHiddenFrame A (1 : Matrix (Fin k) (Fin k) ℝ)
  have hI : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ stiefel k k := by
    change (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1 = 1
    simp
  have hW₀ : W₀ ∈ stiefel (k+k) k :=
    cg_hiddenFrame_stiefel (cg_frame_cross_contraction U W hU hW) hI
  have hC : Uᵀ * W = U₀ᵀ * W₀ := (cg_canonical_frame_cross A).symm
  obtain ⟨p,hp,hnear⟩ := hcover _ ⟨g',hg',W₀,hW₀,rfl⟩
  let p₀ : N := ⟨p,hp⟩
  refine ⟨S p₀,Finset.mem_image.mpr ⟨p₀,Finset.mem_attach _ _,rfl⟩,?_⟩
  have HF := (cg_protocol_exact_witness (P₀ : Measure (Vec (k+k) × Bool))
    hP₀ U₀ (V p₀) hU₀ (hV p₀) f (g p₀) (hF f hf) (hF _ (hg p₀)) h0 h1).2
  change cg_screenBenchmark (P₀ : Measure (Vec (k+k) × Bool)) (frameRule f U₀)
    (frameRule (g p₀) (V p₀)) (matVec U₀ᵀ ⁻¹' S p₀) η = _ at HF
  rw [← hEq p₀] at HF
  have H0 := env f hf (g p₀) (hg p₀) (U₀ᵀ * V p₀) (cg_frame_cross_contraction U₀ _ hU₀ (hV p₀))
  have hfR : Measurable (frameRule f U₀) := (hF f hf).comp (cg_matVec_continuous U₀ᵀ).measurable
  have hgR : Measurable (frameRule g' W₀) := (hF g' hg').comp (cg_matVec_continuous W₀ᵀ).measurable
  have hpR : Measurable p := by
    rw [show p = frameRule (g p₀) (V p₀) from hEq p₀]
    exact (hF _ (hg p₀)).comp (cg_matVec_continuous (V p₀)ᵀ).measurable
  rw [cg_screen_bench_eq_of_cross P (P₀ : Measure (Vec (k+k) × Bool)) hP hP₀
    U W U₀ W₀ hU hW hU₀ hW₀ hC f g' (hF f hf) (hF g' hg') (hS p₀) η]
  have Hr := cg_screen_bench_robust (P₀ : Measure (Vec (k+k) × Bool)) hP₀
    (frameRule f U₀) (frameRule g' W₀) p hfR hgR hpR
    ((hS p₀).preimage (cg_matVec_continuous U₀ᵀ).measurable) η
  change _ ≤ _ + cgDisagreement (frameRule g' W₀) p at Hr
  change cg_screenBenchmark (P₀ : Measure (Vec (k+k) × Bool)) (frameRule f U₀) p
    (matVec U₀ᵀ ⁻¹' S p₀) η = _ at HF
  linarith

end CondGeoVerif
end CGSource139

-- CGConstantTestScore
section CGSource140

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

noncomputable def cg_screenScore {d : ℕ} (f : Vec d → Bool) (T : Set (Vec d)) (η : ℝ)
    (x : Vec d × Bool) : ℝ :=
  (1 + ({x | f x.1 ≠ x.2 ∧ x.1 ∈ T} : Set (Vec d × Bool)).indicator (fun _ => 1) x -
    (Prod.fst ⁻¹' T).indicator (fun _ => η) x) / 2

theorem cg_screenScore_mem_Icc {d : ℕ} (f : Vec d → Bool) (T : Set (Vec d)) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (x : Vec d × Bool) : cg_screenScore f T η x ∈ Icc (0:ℝ) 1 := by
  classical
  by_cases hT : x.1 ∈ T
  · by_cases hf : f x.1 ≠ x.2
    · simp [cg_screenScore,hT,hf]
      constructor <;> linarith
    · simp [cg_screenScore,hT,hf]
      constructor <;> linarith
  · norm_num [cg_screenScore,hT]

theorem cg_screenScore_measurable {d : ℕ} (f : Vec d → Bool) (hf : Measurable f)
    {T : Set (Vec d)} (hT : MeasurableSet T) (η : ℝ) : Measurable (cg_screenScore f T η) := by
  have H := (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd).compl.inter (measurable_fst hT)
  unfold cg_screenScore
  exact ((measurable_const.add (measurable_const.indicator H)).sub
    (measurable_const.indicator (measurable_fst hT))).div_const 2

theorem cg_screenScore_mean {d : ℕ} (P : Measure (Vec d × Bool)) [IsProbabilityMeasure P]
    (hG : GaussMarginal P) (f : Vec d → Bool) (hf : Measurable f)
    {T : Set (Vec d)} (hT : MeasurableSet T) (η : ℝ) :
    (∫ x, cg_screenScore f T η x ∂P) =
      (1 + P.real {x | f x.1 ≠ x.2 ∧ x.1 ∈ T} - η * (gauss d).real T) / 2 := by
  let R : Set (Vec d × Bool) := {x | f x.1 ≠ x.2 ∧ x.1 ∈ T}
  let S : Set (Vec d × Bool) := Prod.fst ⁻¹' T
  have hR : MeasurableSet R := (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd).compl.inter
    (measurable_fst hT)
  have hS : MeasurableSet S := measurable_fst hT
  let a := R.indicator (fun _ => (1:ℝ))
  let b := S.indicator (fun _ => η)
  have ha : Integrable a P := (integrable_const 1).indicator hR
  have hb : Integrable b P := (integrable_const η).indicator hS
  have H : (∫ x, a x ∂P) = P.real R := by
    simp [a,integral_indicator hR,setIntegral_const,Measure.real]
  have K : (∫ x, b x ∂P) = η * (gauss d).real T := by
    rw [show b=S.indicator (fun _ => η) from rfl,integral_indicator hS,setIntegral_const,smul_eq_mul,
      mul_comm,cg_protocol_param_disagreement_real P hG hT]
  let c (x : Vec d × Bool) := 1 + a x
  have hc : Integrable c P := (integrable_const 1).add ha
  have Hc : (∫ x,c x ∂P) = 1 + P.real R := by
    change (∫ x, (1:ℝ) + a x ∂P) = _
    rw [integral_add (integrable_const 1) ha,H]
    simp
  have Hj : (∫ x,c x - b x ∂P) = (∫ x,c x ∂P) - ∫ x,b x ∂P := integral_sub hc hb
  change (∫ x, (c x-b x) / 2 ∂P) = _
  rw [integral_div,Hj,Hc,K]

end CondGeoVerif
end CGSource140

-- CGConstantUpper
section CGSource141

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

set_option maxHeartbeats 1500000 in
theorem cg_protocol_constant_upper {k : ℕ} (F : Set (Vec k → Bool)) (hFne : F.Nonempty)
    (hFm : ∀ f ∈ F, Measurable f) (hFtb : GaussTotallyBounded F) {η ε : ℝ}
    (h0 : 0 < η) (h1 : η < 1 / 2) (he : 0 < ε)
    (env : ∀ f ∈ F, ∀ g ∈ F, ∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A → Jprog 0 f g A η ≤ 0) :
    ∃ (C : ℝ) (F₀ : Finset (Vec k → Bool)), (↑F₀ : Set (Vec k → Bool)) ⊆ F ∧
      ∀ d : ℕ, k ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
        ∃ (Msg : Type) (V : OneMsgVerifier d Msg) (Hon : HonestProver d Msg),
          ProperIn V (↑F₀ : Set (Vec k → Bool)) ∧ OMSound V (projClass F d) ε δ ∧
          OMMassartComplete V Hon (projClass F d) η ε δ ∧
          (V.m : ℝ) ≤ C * Real.log (1 / δ) ∧ (Hon.mP : ℝ) ≤ C * (d + Real.log (1 / δ)) := by
  classical
  let ρ := ε/4
  let t := ε/32
  let e := (1-2*η)*(ε/16)
  let level := (1+ε/8)/2
  have he' : 0 < e := mul_pos (by linarith) (by linarith)
  have ht : 0 < t := by dsimp [t]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨F₀,hF₀,hnet⟩ := hFtb (e/4) (by positivity)
  have hnet' : ∀ f ∈ F, ∃ g ∈ F₀, cgDisagreement f g ≤ e/4 := hnet
  obtain ⟨CP,hCP,learn⟩ := cg_finite_projection_learner F₀ hF₀ hFm he' hnet'
  obtain ⟨_,_,net⟩ := cg_projection_family_net F₀ hF₀ hFm hρ (by
    intro f hf
    obtain ⟨g,hg,hfg⟩ := hnet' f hf
    refine ⟨g,hg,hfg.trans ?_⟩
    dsimp [e,ρ]
    nlinarith only [mul_nonneg h0.le he.le,he.le])
  obtain ⟨N,hN0,hcover,_⟩ := net (k+k)
  have hsub : (↑N : Set _) ⊆ projClass F (k+k) := fun h hh => by
    obtain ⟨g,hg,V,hV,rfl⟩ := hN0 hh
    exact ⟨g,hF₀ hg,V,hV,rfl⟩
  have hcert (f) (hf : f ∈ F) := cg_protocol_finite_witnesses F hFm h0 (by linarith) env N hsub hcover f hf
  let Tn := max (1:ℝ) (N.card : ℝ)
  obtain ⟨CV,hCV,hcost⟩ := cg_exponential_budget Tn 1 t (le_max_left _ _) le_rfl ht k
  let C := 2*(CV+CP)
  refine ⟨C,F₀,hF₀,?_⟩
  intro d hd δ hd0 hd1
  let H := projClass F d
  have hH : H.Nonempty := cg_projection_nonempty hFne hd
  have hδ0 : 0 < δ/2 := by positivity
  have hδ1 : δ/2 ≤ 1/4 := by linarith
  obtain ⟨p,L,_,hp,hm,_,hlf,hpick,hl,hlearn⟩ := learn d hH (δ/2) hδ0 hδ1
  obtain ⟨n,hn,hnB,hnExp⟩ := hcost 0 (δ/2) hδ0 hδ1
  have hnB' : (n : ℝ) ≤ CV * Real.log (1/(δ/2)) := by simpa using hnB
  have hnExp' : Tn * (2 * Real.exp (-(2 * (n : ℝ) * t^2))) ≤ δ/2 := by simpa using hnExp
  let Msg := Set.range L
  letI : Finite Msg := hlf.to_subtype
  letI : MeasurableSpace Msg := ⊤
  letI : MeasurableSingletonClass Msg := ⟨fun _ => trivial⟩
  let pred (m : Msg) := m.val
  let route (s : Fin p → Vec d × Bool) : Msg := ⟨L s,⟨s,rfl⟩⟩
  have hroute : Measurable route := by
    apply measurable_to_countable'
    intro m
    have Hset : route ⁻¹' ({m} : Set Msg) = {s | L s = m.val} := by
      ext s
      simp [route,Subtype.ext_iff]
    rw [Hset]
    exact hpick m.val
  have hpr (m : Msg) : pred m ∈ projClass (↑F₀ : Set (Vec k → Bool)) d := by
    obtain ⟨s,hs⟩ := m.property
    change L s = pred m at hs
    rw [← hs]
    exact hl s
  have hmsg (m : Msg) : ∃ f ∈ (↑F₀ : Set (Vec k → Bool)), ∃ U ∈ stiefel d k, pred m = frameRule f U := hpr m
  choose f hf U hU hEq using hmsg
  have hfm (m : Msg) : Measurable (f m) := hFm _ (hF₀ (hf m))
  have hpred (m : Msg) : Measurable (pred m) := by
    rw [hEq m]
    exact (hfm m).comp (cg_matVec_continuous (U m)ᵀ).measurable
  choose B hBM hBN hBW using (fun m : Msg => hcert (f m) (hF₀ (hf m)))
  let region (m : Msg) (b : Set (Vec k)) := matVec (U m)ᵀ ⁻¹' b
  have hreg (m : Msg) (b) (hb : b ∈ B m) : MeasurableSet (region m b) :=
    (hBM m b hb).preimage (cg_matVec_continuous (U m)ᵀ).measurable
  let score (m : Msg) (b : Set (Vec k)) := cg_screenScore (pred m) (region m b) η
  let A (m : Msg) := cg_screenPass (n := n) (B m) (score m) level
  have hmScore (m : Msg) (b) (hb : b ∈ B m) : Measurable (score m b) :=
    cg_screenScore_measurable (pred m) (hpred m) (hreg m b hb) η
  have hAm (m : Msg) : Measurable (A m) := cg_screenPass_measurable (B m) (score m) (hmScore m) level
  let V := cg_screenVerifier n pred hpred A hAm
  let Hon := cg_screenHonest p route
  let bad (Q : ProbabilityMeasure (Vec d × Bool)) (m : Msg) : Set (Fin n → Vec d × Bool) :=
    {s | ∃ b ∈ B m, t < |cg_holdoutMean (score m b) s - ∫ x, score m b x ∂(Q : Measure (Vec d × Bool))|}
  have hmean (m : Msg) (b) (hb : b ∈ B m) : Measurable (cg_holdoutMean (score m b) (n:=n)) :=
    (Finset.measurable_sum _ fun z _ => (hmScore m b hb).comp (measurable_pi_apply z)).div_const _
  have badM (Q) (m) : MeasurableSet (bad Q m) := by
    have Hset : bad Q m = ⋃ b ∈ B m, {s | t < |cg_holdoutMean (score m b) s -
        ∫ x, score m b x ∂(Q : Measure (Vec d × Bool))|} := by ext s; simp [bad]
    rw [Hset]
    exact (B m).finite_toSet.measurableSet_biUnion (fun b hb =>
      measurableSet_lt measurable_const ((hmean m b hb).sub_const _).abs)
  have hbad (Q) (m) : sampleLaw Q n (bad Q m) ≤ ENNReal.ofReal (δ/2) := by
    letI : IsProbabilityMeasure (sampleLaw Q n) := by unfold sampleLaw; infer_instance
    apply cg_protocol_real_to_measure_upper (sampleLaw Q n)
    apply (cg_protocol_batch_concentration (Q : Measure (Vec d × Bool)) (B m) (score m) (hmScore m)
      (fun b _ x => cg_screenScore_mem_Icc _ _ h0.le (by linarith) x) ht hn).trans
    exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (hBN m)).trans (le_max_right _ _)) (by positivity)).trans hnExp'
  have scDiff (Q) (m) (s) (hs : s ∉ bad Q m) (b) (hb : b ∈ B m) :
      |cg_holdoutMean (score m b) s - ∫ x, score m b x ∂(Q : Measure (Vec d × Bool))| ≤ t :=
    le_of_not_gt (fun h => hs ⟨b,hb,h⟩)
  have hscore (Q : ProbabilityMeasure (Vec d × Bool)) (hQ : GaussMarginal (Q : Measure (Vec d × Bool)))
      (m) (b) (hb : b ∈ B m) :
      (∫ x, score m b x ∂(Q : Measure (Vec d × Bool))) =
        (1 + (Q : Measure (Vec d × Bool)).real {x | pred m x.1 ≠ x.2 ∧ x.1 ∈ region m b} -
          η * (gauss d).real (region m b)) / 2 :=
    cg_screenScore_mean _ hQ _ (hpred m) (hreg m b hb) η
  have hproper : ProperIn V (↑F₀ : Set (Vec k → Bool)) := by
    intro m s w g hg
    by_cases H : A m s = true
    · have h : pred m = g := by simpa [V,cg_screenVerifier,H] using hg
      exact h ▸ hpr m
    · simp [V,cg_screenVerifier,H] at hg
  have hsnd : OMSound V H ε δ := by
    refine cg_protocol_screen_sound pred hpred A hAm H bad (fun Q _ m =>
      (hbad Q m).trans (ENNReal.ofReal_le_ofReal (by linarith))) ?_
    intro Q hQ m s hs ha
    let P : Measure (Vec d × Bool) := Q
    have hpass (b) (hb : b ∈ B m) : cg_holdoutMean (score m b) s ≤ level := by
      have H : ∀ i ∈ B m, cg_holdoutMean (score m i) s ≤ level := by
        simpa [A,cg_screenPass] using ha
      exact H b hb
    letI : Nonempty H := hH.to_subtype
    suffices h : risk (Q : Measure (Vec d × Bool)) (pred m) - ε ≤ opt (Q : Measure (Vec d × Bool)) H by linarith
    unfold opt
    apply le_ciInf
    intro g
    obtain ⟨b,hb,hr⟩ := hBW m P hQ (U m) (hU m) g.val g.property
    rw [← hEq m] at hr
    have hdt := (abs_le.mp (scDiff Q m s hs b hb)).1
    rw [hscore Q hQ m b hb] at hdt
    have htst : P.real {x | pred m x.1 ≠ x.2 ∧ x.1 ∈ region m b} ≤
        η * P.real (Prod.fst ⁻¹' region m b) + 3*ε/16 := by
      rw [cg_protocol_param_disagreement_real P hQ (hreg m b hb)]
      change -(ε/32) ≤ cg_holdoutMean (score m b) s -
        (1 + P.real {x | pred m x.1 ≠ x.2 ∧ x.1 ∈ region m b} - η*(gauss d).real (region m b))/2 at hdt
      have hR : cg_holdoutMean (score m b) s ≤ (1+ε/8)/2 := hpass b hb
      linarith only [hdt,hR]
    have hgap := cg_risk_test_certificate P (pred m) g.val (hpred m)
      (cg_proj_measurable hFm g.val g.property) (hreg m b hb) htst hr
    dsimp [ρ] at hgap
    linarith
  let badP (Q : ProbabilityMeasure (Vec d × Bool)) (g : Vec d → Bool) : Set (Fin p → Vec d × Bool) :=
    {s | risk (Q : Measure (Vec d × Bool)) g + e < risk (Q : Measure (Vec d × Bool)) (L s)}
  have hcomp : OMMassartComplete V Hon H η ε δ := by
    refine cg_protocol_screen_complete pred hpred A hAm route hroute H (ENNReal.ofReal (δ/2))
      (ENNReal.ofReal (δ/2)) ?bd bad badP badM hbad ?bdP ?good
    case bd =>
      rw [← ENNReal.ofReal_add hδ0.le hδ0.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    case bdP =>
      intro Q hQ g hg _
      letI : IsProbabilityMeasure (sampleLaw Q p) := by unfold sampleLaw; infer_instance
      apply cg_protocol_real_to_measure_upper (sampleLaw Q p)
      let Qn : Measure (Fin p → Vec d × Bool) := sampleLaw Q p
      let S : Set (Fin p → Vec d × Bool) := {xs | ∃ u ∈ H,
        cgRisk (Q : Measure (Vec d × Bool)) u + e < cgRisk (Q : Measure (Vec d × Bool)) (L xs)}
      have hsub : badP Q g ⊆ S := fun _ hx => ⟨g,hg,hx⟩
      exact (measureReal_mono (μ := Qn) hsub).trans (hlearn (Q : Measure (Vec d × Bool)) Q.prop hQ)
    intro Q hQ g hg hM s w hs hw
    let P : Measure (Vec d × Bool) := Q
    let h := pred (route s)
    have hclose : risk P h ≤ risk P g + e := le_of_not_gt hs
    have hgm := cg_proj_measurable hFm g hg
    have hdis : (gauss d).real {x | g x ≠ h x} ≤ ε/16 := by
      have hh := cg_protocol_massart_gap P hQ g h hgm (hpred (route s)) h0.le hM
      have hη : 0 < 1-2*η := by linarith
      apply le_of_mul_le_mul_left _ hη
      dsimp [e] at hclose
      linarith
    have hop : opt P H = risk P g := by
      letI : Nonempty H := hH.to_subtype
      apply le_antisymm
      · exact ciInf_le ⟨0,fun _ ⟨_,h⟩ => h ▸ ENNReal.toReal_nonneg⟩ (⟨g,hg⟩ : H)
      · apply le_ciInf
        intro u
        have hgap := cg_protocol_massart_gap P hQ g u.val hgm
          (cg_proj_measurable hFm u.val u.property) h0.le hM
        linarith [mul_nonneg (show 0 ≤ 1-2*η by linarith)
          (show 0 ≤ (gauss d).real {x | g x ≠ u.val x} from ENNReal.toReal_nonneg)]
    refine ⟨?_,?_⟩
    · simp only [A,cg_screenPass,decide_eq_true_eq]
      intro b hb
      have hD := cg_protocol_massart_check_transfer P hQ g h hgm (hpred (route s))
        h0.le hM (hreg (route s) b hb)
      have hh := (abs_le.mp (scDiff Q (route s) w hw b hb)).2
      rw [hscore Q hQ (route s) b hb] at hh
      change cg_holdoutMean (score (route s) b) w -
        (1 + P.real {x | h x.1 ≠ x.2 ∧ x.1 ∈ region (route s) b} -
          η * (gauss d).real (region (route s) b))/2 ≤ ε/32 at hh
      change cg_holdoutMean (score (route s) b) w ≤ (1+ε/8)/2
      linarith only [hD,hh,hdis]
    · change risk P h ≤ opt P H + ε
      rw [hop]
      dsimp [e] at hclose
      nlinarith [mul_nonneg h0.le he.le]
  have hlog : Real.log (1/(δ/2)) ≤ 2*Real.log (1/δ) := by
    rw [show (1:ℝ)/(δ/2) = 2*(1/δ) by field_simp, Real.log_mul (by norm_num) (by positivity)]
    have hl := Real.log_le_log (by norm_num : (0:ℝ)< 2) (show (2:ℝ)≤ 1/δ from (le_div_iff₀ hd0).mpr (by linarith))
    linarith
  have hl0 : 0 ≤ Real.log (1/δ) := Real.log_nonneg ((le_div_iff₀ hd0).mpr (by linarith))
  refine ⟨Msg,V,Hon,hproper,hsnd,hcomp,?_,?_⟩
  · change (n:ℝ) ≤ C * Real.log (1/δ)
    dsimp [C]
    nlinarith only [hnB',mul_le_mul_of_nonneg_left hlog hCV.le,mul_nonneg hCP.le hl0]
  · change (p:ℝ) ≤ C * (d+Real.log (1/δ))
    dsimp [C]
    have h := mul_le_mul_of_nonneg_left hlog hCP.le
    have hd0' : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
    nlinarith only [hp,h,mul_nonneg hCP.le hd0',mul_nonneg hCV.le hd0',mul_nonneg hCV.le hl0]

end CondGeoVerif
end CGSource141

-- CGNativeA5Upper
section CGSource142

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel CondGeoVerif
open scoped ENNReal NNReal RealInnerProductSpace Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000 in
theorem cg_protocol_native_A5_upper {K : ℕ} (hK : 1 ≤ K) :
    ∃ CK : ℝ, ∀ F : Set (Vec K → Bool), F.Nonempty → (∀ f ∈ F, Measurable f) →
    GaussTotallyBounded F → ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ((∀ f ∈ F, ∀ g ∈ F, ∀ A : Matrix (Fin K) (Fin K) ℝ, IsContraction A →
          Jprog 0 f g A η ≤ 0) →
        ∃ (C : ℝ) (F₀ : Finset (Vec K → Bool)), (↑F₀ : Set (Vec K → Bool)) ⊆ F ∧
          ∀ d : ℕ, K ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
            ∃ (Msg : Type) (V : OneMsgVerifier d Msg) (Hon : HonestProver d Msg),
              ProperIn V (↑F₀ : Set (Vec K → Bool)) ∧ OMSound V (projClass F d) ε δ ∧
              OMMassartComplete V Hon (projClass F d) η ε δ ∧
              (V.m : ℝ) ≤ C * Real.log (1 / δ) ∧ (Hon.mP : ℝ) ≤ C * (d + Real.log (1 / δ))) ∧
      ((∀ f ∈ F, ∀ g ∈ F, ∀ A : Matrix (Fin K) (Fin K) ℝ, IsContraction A →
          Jprog 1 f g A η ≤ 0) →
        ∃ (C : ℝ) (F₀ : Finset (Vec K → Bool)) (N : ℕ), (↑F₀ : Set (Vec K → Bool)) ⊆ F ∧
          (N : ℝ) ≤ K + CK / ε ^ 2 ∧ ∀ d : ℕ, K ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
            ∃ (V : OneMsgVerifier d ((Vec K → Bool) × FrameMsg d N))
              (Hon : HonestProver d ((Vec K → Bool) × FrameMsg d N)),
              ProperIn V (↑F₀ : Set (Vec K → Bool)) ∧ ChecksFrame V Prod.snd ∧
              OMSound V (projClass F d) ε δ ∧ OMMassartComplete V Hon (projClass F d) η ε δ ∧
              (V.m : ℝ) ≤ C * Real.sqrt d * Real.log (1 / δ) ∧
              (Hon.mP : ℝ) ≤ C * (d + Real.log (1 / δ))) ∧
      (∃ (C : ℝ) (F₀ : Finset (Vec K → Bool)), (↑F₀ : Set (Vec K → Bool)) ⊆ F ∧
        ∀ d : ℕ, K ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
          ∃ (Msg : Type) (V : OneMsgVerifier d Msg) (Hon : HonestProver d Msg),
            ProperIn V (↑F₀ : Set (Vec K → Bool)) ∧ OMSound V (projClass F d) ε δ ∧
            OMMassartComplete V Hon (projClass F d) η ε δ ∧
            (V.m : ℝ) ≤ C * (d + Real.log (1 / δ)) ∧
            (Hon.mP : ℝ) ≤ C * (d + Real.log (1 / δ))) := by
  obtain ⟨CK,hSquare⟩ := cg_protocol_square_root_upper hK
  refine ⟨CK,fun F hFn hF hTot η h0 h1 ε he he1 => ?_⟩
  refine ⟨fun h0env => cg_protocol_constant_upper F hFn hF hTot h0 h1 he h0env,?_⟩
  exact ⟨hSquare F hFn hF hTot η h0 h1 ε he he1,
    cg_native_linear_upper F hFn hF hTot η he⟩
end CGSource142

-- CGProtocolAllocation
section CGSource143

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
end CGSource143

-- CGMainLowerReduction
section CGSource144

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

set_option maxHeartbeats 850000 in
theorem cg_protocol_Jprog_order {k : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    Jprog 1 f g A η ≤ Jprog 0 f g A η := by
  let D := Dfga f g A
  have hD := cg_Dfga_joint f g hf hg A
  have hsection (u : Vec k) : Measurable (D u) := hD.comp (measurable_const.prodMk measurable_id)
  let p (u : Vec k) := ((gauss k) {z | D u z = true}).toReal
  have hp : Measurable p := by
    have H := hD (measurableSet_singleton true)
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left H)
  have hpi : Integrable p (gauss k) :=
    cg_bounded_alloc_integrable hp (fun _ => ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩)
  have HM (j : Fin 2) : Integrable (fun u => Mprog j η (D u)) (gauss k) := by
    have hm := (cg_protocol_measurable_alloc j h0 h1 D hD 1 zero_lt_one).2
    exact cg_bounded_alloc_integrable hm (fun u => cg_Mprog_bounds j h0 h1 (hsection u))
  unfold Jprog
  exact integral_mono (((HM 1).const_mul 2).sub hpi) (((HM 0).const_mul 2).sub hpi)
    (fun u => by linarith [cg_Mprog_order h0 h1 (hsection u)])

theorem cg_main_lower_sqrt_from_proved {k : ℕ} (hk : 1 ≤ k) (F : Set (Vec k → Bool))
    (hFne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f) (hFtb : GaussTotallyBounded F) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∀ f ∈ F, ∀ g ∈ F, ∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A →
      0 < Jprog 0 f g A η → ∀ ε : ℝ, 0 < ε → ε ≤ Jprog 0 f g A η / 8 →
      ∃ (c : ℝ) (L : ℕ), 0 < c ∧ ∀ d : ℕ, 2 * k ≤ d → ∀ V : IVerifier d,
        ∀ Q : ProbabilityMeasure (Vec d × Bool),
          IsLabelLaw (Q : Measure (Vec d × Bool)) (frameRule f (coordFrame d k)) (fun _ => η) →
          ICompleteAt V Q (projClass F d) ε (1 / 3) → ISound V (projClass F d) ε (1 / 3) →
            c * Real.sqrt d ≤ (V.m : ℝ) + L := by
  intro f hf g hg A hA hΓ ε he₀ he
  let Γ := Jprog 0 f g A η
  let ell : ℕ := ⌈128*Real.log 24/(Γ/2)^2⌉₊
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine ⟨(100*(k:ℝ))⁻¹/2,ell,by positivity,?_⟩
  intro d hd V Q hQ hc hs
  have hdR : (2 : ℝ)*k ≤ d := by exact_mod_cast hd
  have h := (theorem_A_5_lower hk hd F hFne hFm hFtb hη0 hη1
    f g hf hg A hA 0 Γ rfl hΓ ε he₀ he Q hQ V hc hs).1 rfl
  change Real.sqrt ((d : ℝ)-k)/(100*k) < _ at h
  have hsd : Real.sqrt d / 2 ≤ Real.sqrt ((d : ℝ)-k) := by
    calc
      _ = Real.sqrt ((d : ℝ)/4) := by rw [Real.sqrt_div (by positivity)]; norm_num
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have hsc : (100*(k:ℝ))⁻¹/2 * Real.sqrt d = (Real.sqrt d / 2)/(100*k) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hsc]
  exact (div_le_div_of_nonneg_right hsd (by positivity)).trans h.le

theorem cg_main_lower_linear_from_proved {k : ℕ} (hk : 1 ≤ k) (F : Set (Vec k → Bool))
    (hFne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f) (hFtb : GaussTotallyBounded F) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∀ f ∈ F, ∀ g ∈ F, ∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A →
      0 < Jprog 1 f g A η → ∀ ε : ℝ, 0 < ε → ε ≤ Jprog 1 f g A η / 8 →
      ∃ (c : ℝ) (L : ℕ), 0 < c ∧ ∀ d : ℕ, 2 * k ≤ d → ∀ V : IVerifier d,
        ∀ Q : ProbabilityMeasure (Vec d × Bool),
          IsLabelLaw (Q : Measure (Vec d × Bool)) (frameRule f (coordFrame d k)) (fun _ => η) →
          ICompleteAt V Q (projClass F d) ε (1 / 3) → ISound V (projClass F d) ε (1 / 3) →
            c * (d : ℝ) ≤ (V.m : ℝ) + L := by
  intro f hf g hg A hA hΓ ε he₀ he
  let Γ := Jprog 1 f g A η
  let ell : ℕ := ⌈128*Real.log 24/(Γ/2)^2⌉₊
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine ⟨(100*(k:ℝ)^2)⁻¹/2,ell,by positivity,?_⟩
  intro d hd V Q hQ hc hs
  have hdR : (2 : ℝ)*k ≤ d := by exact_mod_cast hd
  have h := (theorem_A_5_lower hk hd F hFne hFm hFtb hη0 hη1
    f g hf hg A hA 1 Γ rfl hΓ ε he₀ he Q hQ V hc hs).2 rfl
  have hsc : (100*(k:ℝ)^2)⁻¹/2 * (d:ℝ) = ((d:ℝ)/2)/(100*k^2) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hsc]
  exact (div_le_div_of_nonneg_right (show (d:ℝ)/2 ≤ (d:ℝ)-k by linarith) (by positivity)).trans h.le

end CondGeoVerif
end CGSource144
open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel CondGeoVerif
open scoped ENNReal NNReal RealInnerProductSpace Matrix
set_option autoImplicit false
set_option maxHeartbeats 850000 in
theorem solution {k : ℕ} (hk : 1 ≤ k) (F : Set (Vec k → Bool)) (hFne : F.Nonempty)
    (hFm : ∀ f ∈ F, Measurable f) (hFtb : GaussTotallyBounded F) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1 / 2) :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ((∀ f ∈ F, ∀ g ∈ F, ∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A →
          Jprog 0 f g A η ≤ 0) →
        ∃ (C : ℝ) (F₀ : Finset (Vec k → Bool)), (↑F₀ : Set (Vec k → Bool)) ⊆ F ∧
          ∀ d : ℕ, k ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
            ∃ (Msg : Type) (V : OneMsgVerifier d Msg) (Hon : HonestProver d Msg),
              ProperIn V (↑F₀ : Set (Vec k → Bool)) ∧ OMSound V (projClass F d) ε δ ∧
              OMMassartComplete V Hon (projClass F d) η ε δ ∧
              (V.m : ℝ) ≤ C * Real.log (1 / δ) ∧ (Hon.mP : ℝ) ≤ C * (d + Real.log (1 / δ))) ∧
      ((∀ f ∈ F, ∀ g ∈ F, ∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A →
          Jprog 1 f g A η ≤ 0) →
        ∃ (C : ℝ) (F₀ : Finset (Vec k → Bool)), (↑F₀ : Set (Vec k → Bool)) ⊆ F ∧
          ∀ d : ℕ, k ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
            ∃ (Msg : Type) (V : OneMsgVerifier d Msg) (Hon : HonestProver d Msg),
              ProperIn V (↑F₀ : Set (Vec k → Bool)) ∧ OMSound V (projClass F d) ε δ ∧
              OMMassartComplete V Hon (projClass F d) η ε δ ∧
              (V.m : ℝ) ≤ C * Real.sqrt d * Real.log (1 / δ) ∧
              (Hon.mP : ℝ) ≤ C * (d + Real.log (1 / δ))) ∧
      (∃ (C : ℝ) (F₀ : Finset (Vec k → Bool)), (↑F₀ : Set (Vec k → Bool)) ⊆ F ∧
        ∀ d : ℕ, k ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
          ∃ (Msg : Type) (V : OneMsgVerifier d Msg) (Hon : HonestProver d Msg),
            ProperIn V (↑F₀ : Set (Vec k → Bool)) ∧ OMSound V (projClass F d) ε δ ∧
            OMMassartComplete V Hon (projClass F d) η ε δ ∧
            (V.m : ℝ) ≤ C * (d + Real.log (1 / δ)) ∧
            (Hon.mP : ℝ) ≤ C * (d + Real.log (1 / δ)))) ∧
    (∀ f ∈ F, ∀ g ∈ F, ∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A →
      0 < Jprog 0 f g A η → ∀ ε : ℝ, 0 < ε → ε ≤ Jprog 0 f g A η / 8 →
        ∃ (c : ℝ) (L : ℕ), 0 < c ∧ ∀ d : ℕ, 2 * k ≤ d → ∀ V : IVerifier d,
          ∀ Q : ProbabilityMeasure (Vec d × Bool),
            IsLabelLaw (Q : Measure (Vec d × Bool)) (frameRule f (coordFrame d k)) (fun _ => η) →
            ICompleteAt V Q (projClass F d) ε (1 / 3) → ISound V (projClass F d) ε (1 / 3) →
              c * Real.sqrt d ≤ (V.m : ℝ) + L) ∧
    (∀ f ∈ F, ∀ g ∈ F, ∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A →
      0 < Jprog 1 f g A η → ∀ ε : ℝ, 0 < ε → ε ≤ Jprog 1 f g A η / 8 →
        ∃ (c : ℝ) (L : ℕ), 0 < c ∧ ∀ d : ℕ, 2 * k ≤ d → ∀ V : IVerifier d,
          ∀ Q : ProbabilityMeasure (Vec d × Bool),
            IsLabelLaw (Q : Measure (Vec d × Bool)) (frameRule f (coordFrame d k)) (fun _ => η) →
            ICompleteAt V Q (projClass F d) ε (1 / 3) → ISound V (projClass F d) ε (1 / 3) →
              c * (d : ℝ) ≤ (V.m : ℝ) + L) ∧
    (∀ f ∈ F, ∀ g ∈ F, ∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A →
      Jprog 1 f g A η ≤ Jprog 0 f g A η) := by
  refine ⟨?_,cg_main_lower_sqrt_from_proved hk F hFne hFm hFtb hη0 hη1,
    cg_main_lower_linear_from_proved hk F hFne hFm hFtb hη0 hη1,?_⟩
  · intro ε hε hε1
    obtain ⟨CK,H⟩ := cg_protocol_native_A5_upper hk
    obtain ⟨h0,h1,h2⟩ := H F hFne hFm hFtb η hη0 hη1 ε hε hε1
    refine ⟨h0,?_,h2⟩
    intro E
    obtain ⟨C,F₀,N,hsub,hN,T⟩ := h1 E
    refine ⟨C,F₀,hsub,fun d hd δ hδ hδ' => ?_⟩
    obtain ⟨V,Hon,hproper,hcheck,hs,hc,hm,hp⟩ := T d hd δ hδ hδ'
    exact ⟨_,V,Hon,hproper,hs,hc,hm,hp⟩
  · intro f hf g hg A _
    exact cg_protocol_Jprog_order hη0.le (by linarith) f g (hFm f hf) (hFm g hg) A
#print axioms solution
