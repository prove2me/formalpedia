-- Prove2me | solution 1 for finiteTimeBandRestrictionLawFromJointPrefixCountsV10
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:52:40.077741+00:00
-- url     : https://prove2.me/submissions/a265bda5-ce10-4a40-860c-10d2ce0ff1fe

import Theorems.hex_75.hex_3e.Thm_lawsOfFiniteRandomMeasuresDeterminedByGeneratingPiCountsV10
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω Ω' E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → Measure (NNReal × E)) (Y : Ω' → Measure (NNReal × E))
    (hX : Measurable X) (hY : Measurable Y)
    (H : NNReal) (D : Set E) (hD : MeasurableSet D)
    (hPX : ∀ᵐ w ∂P, X w (Ioc 0 H ×ˢ D) ≠ ⊤) (hQY : ∀ᵐ w ∂Q, Y w (Ioc 0 H ×ˢ D) ≠ ⊤)
    (hLaw : ∀ (J : Type) [Finite J] (t : J → NNReal), (∀ j, t j ≤ H) →
      ∀ B : J → Set E, (∀ j, MeasurableSet (B j)) → (∀ j, B j ⊆ D) →
      Measure.map (fun w j => X w (Ioc 0 (t j) ×ˢ B j)) P =
        Measure.map (fun w j => Y w (Ioc 0 (t j) ×ˢ B j)) Q) :
    Measure.map (fun w => (X w).restrict (Ioc 0 H ×ˢ D)) P =
      Measure.map (fun w => (Y w).restrict (Ioc 0 H ×ˢ D)) Q := by
  classical
  let W := Ioc 0 H ×ˢ D
  have hW : MeasurableSet W := measurableSet_Ioc.prod hD
  let R (μ : Measure (NNReal × E)) := μ.restrict W
  have hR : Measurable R := by
    apply Measure.measurable_of_measurable_coe
    intro U hU
    simpa only [R,Measure.restrict_apply hU] using Measure.measurable_coe (hU.inter hW)
  let T := Set.image2 (· ×ˢ ·) (Set.range (Iic : NNReal → Set NNReal)) {B : Set E | MeasurableSet B}
  let S := insert Set.univ T
  have hI : (inferInstance : MeasurableSpace NNReal) = MeasurableSpace.generateFrom (Set.range Iic) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic NNReal)
  have hC : IsCountablySpanning (Set.range (Iic : NNReal → Set NNReal)) := by
    refine ⟨fun n : Nat => Iic (n:NNReal),fun n => ⟨(n:NNReal),rfl⟩,?_⟩
    ext x
    exact ⟨fun _ => Set.mem_univ _,fun _ => Set.mem_iUnion.mpr (exists_nat_ge x)⟩
  have hgen : (inferInstance : MeasurableSpace (NNReal × E)) = MeasurableSpace.generateFrom S := by
    rw [show S = insert univ T from rfl,MeasurableSpace.generateFrom_insert_univ]
    exact (generateFrom_eq_prod hI.symm MeasurableSpace.generateFrom_measurableSet hC
      isCountablySpanning_measurableSet).symm
  have hpi : IsPiSystem S := (isPiSystem_Iic.prod MeasurableSpace.isPiSystem_measurableSet).insert_univ
  have hms (s : S) : MeasurableSet s.val := by
    rcases s.property with hu|hp
    · rw [hu]
      exact MeasurableSet.univ
    · rcases hp with ⟨_,⟨u,rfl⟩,B,hB,he⟩
      rw [← he]
      exact measurableSet_Iic.prod hB
  have hex (s : S) : ∃ (t : NNReal) (B : Set E), t ≤ H ∧ MeasurableSet B ∧ B ⊆ D ∧
      s.val ∩ W = Ioc 0 t ×ˢ B := by
    rcases s.property with hu|hp
    · exact ⟨H,D,le_rfl,hD,subset_rfl,by rw [hu,Set.univ_inter]⟩
    · rcases hp with ⟨_,⟨u,rfl⟩,B,hB,he⟩
      refine ⟨min u H,B ∩ D,min_le_right _ _,hB.inter hD,inter_subset_right,?_⟩
      rw [← he]
      ext a
      simp only [W,Set.mem_inter_iff,Set.mem_prod,Set.mem_Iic,Set.mem_Ioc,le_min_iff]
      tauto
  have hfinite {Γ : Type} [MeasurableSpace Γ] (M : Measure Γ)
      (G : Γ → Measure (NNReal × E)) (hG : Measurable G)
      (hF : ∀ᵐ w ∂M, G w W ≠ ⊤) :
      ∀ᵐ μ ∂Measure.map (fun w => R (G w)) M, μ univ ≠ ⊤ := by
    apply (ae_map_iff ((hR.comp hG).aemeasurable)
      ((measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const).compl)).mpr
    change ∀ᵐ w ∂M, (G w).restrict W univ ≠ ⊤
    simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using hF
  apply lawsOfFiniteRandomMeasuresDeterminedByGeneratingPiCountsV10 S hgen hpi
    (Set.mem_insert _ _) _ _ (hfinite P X hX hPX) (hfinite Q Y hY hQY)
  intro I
  let t (i : I) := (hex i.val).choose
  let B (i : I) := (hex i.val).choose_spec.choose
  have hi (i : I) := (hex i.val).choose_spec.choose_spec
  have hf {Γ : Type} [MeasurableSpace Γ] (M : Measure Γ)
      (G : Γ → Measure (NNReal × E)) (hG : Measurable G) :
      (Measure.map (fun w => R (G w)) M).map (fun μ (i : I) => μ i.val.val) =
        Measure.map (fun w j => G w (Ioc 0 (t j) ×ˢ B j)) M := by
    have hv : Measurable (fun (μ : Measure (NNReal × E)) (i : I) => μ i.val.val) :=
      measurable_pi_lambda _ (fun i => Measure.measurable_coe (hms i.val))
    rw [Measure.map_map (f := fun w => R (G w)) hv (hR.comp hG)]
    congr 1
    funext w i
    exact (Measure.restrict_apply (hms i.val)).trans (congrArg (G w) (hi i).2.2.2)
  exact (hf P X hX).trans ((hLaw I t (fun i => (hi i).1) B (fun i => (hi i).2.1)
    (fun i => (hi i).2.2.1)).trans (hf Q Y hY).symm)
