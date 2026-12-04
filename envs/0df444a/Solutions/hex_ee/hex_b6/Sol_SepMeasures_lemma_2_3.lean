-- Prove2me | solution 1 for SepMeasures.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:51:29.203069+00:00
-- url     : https://prove2.me/submissions/c20a24cb-96e3-4517-9613-291cd8c54c63

import Mathlib
import Definitions.hex_8d.hex_f5.Def_SepMeasures_CutValue
import Definitions.hex_0a.hex_75.Def_SepMeasures_Families
import Definitions.hex_9b.hex_4a.Def_SepMeasures_Bisects
import Theorems.hex_12.hex_58.Thm_BorsukUlam_exists_eq_neg

section
set_option autoImplicit false

open MeasureTheory

namespace SepMeasures.Dev.Common

variable {d : ℕ}

theorem volume_inner_eq (u : E d) (hu : u ≠ 0) (c : ℝ) :
    volume {x : E d | inner ℝ u x = c} = 0 := by
  set a : E d := (c / ‖u‖ ^ 2) • u with ha
  have hau : inner ℝ u a = c := by
    rw [ha, inner_smul_right, real_inner_self_eq_norm_sq]
    have : ‖u‖ ^ 2 ≠ 0 := by
      have := norm_pos_iff.mpr hu; positivity
    field_simp
  set S : Submodule ℝ (E d) := LinearMap.ker (innerSL ℝ u : E d →ₗ[ℝ] ℝ) with hS
  have hS' : S ≠ ⊤ := by
    intro h
    have : u ∈ S := h ▸ Submodule.mem_top
    rw [hS, LinearMap.mem_ker] at this
    have h2 : inner ℝ u u = (0:ℝ) := this
    exact hu (inner_self_eq_zero.mp h2)
  have h0 := Measure.addHaar_submodule (volume : Measure (E d)) S hS'
  have : {x : E d | inner ℝ u x = c} = (fun x => x + (-a)) ⁻¹' (S : Set (E d)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, hS, LinearMap.mem_ker]
    change _ ↔ inner ℝ u (x + -a) = (0:ℝ)
    rw [inner_add_right, inner_neg_right, hau]
    constructor <;> intro h <;> linarith
  rw [this, measure_preimage_add_right]
  exact h0

end SepMeasures.Dev.Common
end

section
set_option autoImplicit false

open MeasureTheory

namespace SepMeasures.Dev.Ham

open SepMeasures.Dev.Common

variable {d : ℕ}

abbrev S (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- the normal part of a point of `ℝ^{d+1}` -/
noncomputable def tl (v : EuclideanSpace ℝ (Fin (d + 1))) : E d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i => v i.succ

theorem tl_continuous : Continuous (tl (d := d)) := by
  unfold tl
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  exact (PiLp.continuous_apply 2 (fun _ : Fin (d+1) => ℝ) i.succ)

theorem tl_neg (v : EuclideanSpace ℝ (Fin (d + 1))) : tl (-v) = -tl v := by
  ext i; simp [tl]

noncomputable def val (v : EuclideanSpace ℝ (Fin (d + 1))) (x : E d) : ℝ := v 0 + inner ℝ (tl v) x

def posS (v : EuclideanSpace ℝ (Fin (d + 1))) : Set (E d) := {x | 0 < val v x}

theorem val_neg (v : EuclideanSpace ℝ (Fin (d + 1))) (x : E d) : val (-v) x = - val v x := by
  simp [val, tl_neg]; ring

theorem val_continuous_left (x : E d) : Continuous fun v : EuclideanSpace ℝ (Fin (d + 1)) => val v x := by
  unfold val
  exact (PiLp.continuous_apply 2 (fun _ : Fin (d+1) => ℝ) 0).add
    (tl_continuous.inner continuous_const)

theorem measurableSet_posS (v : EuclideanSpace ℝ (Fin (d + 1))) : MeasurableSet (posS v) :=
  (isOpen_lt continuous_const
    (continuous_const.add (continuous_const.inner continuous_id))).measurableSet

theorem ne_zero_of_sphere (v : S d) : (v : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := by
  intro h
  have := v.2
  rw [h] at this
  simp at this

theorem volume_val_zero (v : S d) : volume {x : E d | val v.1 x = 0} = 0 := by
  by_cases h : tl v.1 = 0
  · have h0 : v.1 0 ≠ 0 := by
      intro h0
      apply ne_zero_of_sphere v
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using h0
      · have := congrArg (fun w : E d => w j) h
        simpa [tl] using this
    have : {x : E d | val v.1 x = 0} = ∅ := by
      ext x; simp [val, h, h0]
    rw [this]; simp
  · refine measure_mono_null (fun x hx => ?_) (volume_inner_eq (tl v.1) h (-(v.1 0)))
    simp only [Set.mem_setOf_eq, val] at hx ⊢
    linarith

theorem continuous_measure_posS (m : Measure (E d)) [IsFiniteMeasure m] (hm : m ≪ volume) :
    Continuous fun v : S d => m.real (posS v.1) := by
  have : (fun v : S d => m.real (posS v.1)) =
      fun v : S d => ∫ x, (posS v.1).indicator (fun _ => (1:ℝ)) x ∂m := by
    funext v
    rw [integral_indicator_const _ (measurableSet_posS _)]
    simp
  rw [this]
  refine continuous_iff_continuousAt.mpr fun v0 => ?_
  refine continuousAt_of_dominated (bound := fun _ => (1:ℝ)) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun v =>
      (measurable_const.indicator (measurableSet_posS _)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v => Filter.Eventually.of_forall fun x => ?_
    by_cases h : x ∈ posS v.1 <;> simp [Set.indicator, h]
  · have hae : ∀ᵐ x ∂m, val v0.1 x ≠ 0 := by
      have h0 := hm (volume_val_zero v0)
      rw [ae_iff]
      simpa using h0
    filter_upwards [hae] with x hx
    have hc : Continuous fun v : S d => val v.1 x :=
      (val_continuous_left x).comp continuous_subtype_val
    rcases lt_or_gt_of_ne hx with h | h
    · have hev : ∀ᶠ v : S d in nhds v0, val v.1 x < 0 :=
        (hc.tendsto v0).eventually_lt_const h
      refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [hev] with v hv
      have : x ∉ posS v.1 := by
        simp only [posS, Set.mem_setOf_eq]; linarith
      rw [Set.indicator_of_notMem this]
    · have hev : ∀ᶠ v : S d in nhds v0, 0 < val v.1 x :=
        (hc.tendsto v0).eventually_const_lt h
      refine (continuousAt_const (y := (1:ℝ))).congr ?_
      filter_upwards [hev] with v hv
      have : x ∈ posS v.1 := hv
      rw [Set.indicator_of_mem this]

theorem continuous_signed_posS (s : SignedMeasure (E d))
    (hs : s ≪ᵥ (volume : Measure (E d)).toENNRealVectorMeasure) :
    Continuous fun v : S d => s (posS v.1) := by
  have htv := (SignedMeasure.totalVariation_absolutelyContinuous_iff s volume).1
    ((SignedMeasure.absolutelyContinuous_ennreal_iff s _).1 hs |> fun h => by
      simpa using h)
  have key : (fun v : S d => s (posS v.1)) = fun v : S d =>
      s.toJordanDecomposition.posPart.real (posS v.1)
        - s.toJordanDecomposition.negPart.real (posS v.1) := by
    funext v
    conv_lhs => rw [← s.toSignedMeasure_toJordanDecomposition]
    rw [JordanDecomposition.toSignedMeasure, VectorMeasure.sub_apply,
      Measure.toSignedMeasure_apply_measurable (measurableSet_posS _),
      Measure.toSignedMeasure_apply_measurable (measurableSet_posS _)]
  rw [key]
  exact (continuous_measure_posS _ htv.1).sub (continuous_measure_posS _ htv.2)

end SepMeasures.Dev.Ham

namespace SepMeasures

open SepMeasures.Dev.Common SepMeasures.Dev.Ham in
theorem chk_lemma_2_3 (d n : ℕ) (hnd : n ≤ d) (hn : 0 < n) (s : Fin n → SignedMeasure (E d))
    (hac : ∀ i, s i ≪ᵥ (volume : Measure (E d)).toENNRealVectorMeasure)
    (hcpt : ∀ i, ∃ K : Set (E d), IsCompact K ∧ ∀ A, MeasurableSet A → A ⊆ Kᶜ → s i A = 0)
    (hpos : ∀ A, MeasurableSet A → 0 ≤ s ⟨0, hn⟩ A) (hne : s ⟨0, hn⟩ ≠ 0) :
    ∃ H : Hyp d, ∀ i, Bisects (s i) H := by
  let g : S d → Fin d → ℝ := fun v j =>
    if h : j.val < n then s ⟨j.val, h⟩ (posS v.1) - s ⟨j.val, h⟩ (posS (-v.1)) else 0
  have hneg : Continuous fun v : S d => (-v : S d) := continuous_neg
  have hg : Continuous g := by
    refine continuous_pi fun j => ?_
    by_cases h : j.val < n
    · simp only [g, dif_pos h]
      have h1 := continuous_signed_posS (s ⟨j.val, h⟩) (hac _)
      refine h1.sub ?_
      exact (h1.comp hneg).congr fun v => by simp
    · simp only [g, dif_neg h]
      exact continuous_const
  let f : C(S d, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun v => (EuclideanSpace.equiv (Fin d) ℝ).symm (g v),
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hg⟩
  obtain ⟨v, hv⟩ := BorsukUlam.exists_eq_neg d f
  have hbis : ∀ i : Fin n, s i (posS v.1) = s i (posS (-v.1)) := by
    intro i
    have hid : i.val < d := lt_of_lt_of_le i.2 hnd
    have h1 : g v ⟨i.val, hid⟩ = g (-v) ⟨i.val, hid⟩ := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin d) => w ⟨i.val, hid⟩) hv
      simpa [f] using this
    simp only [g, dif_pos i.2, coe_neg_sphere, neg_neg, Fin.eta] at h1
    linarith
  have htl : tl v.1 ≠ 0 := by
    intro h
    have h0 : v.1 0 ≠ 0 := by
      intro h0
      apply ne_zero_of_sphere v
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using h0
      · have := congrArg (fun w : E d => w j) h
        simpa [tl] using this
    have huniv : s ⟨0, hn⟩ Set.univ = 0 := by
      have hb := hbis ⟨0, hn⟩
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have h1 : posS (d := d) v.1 = ∅ := by
          ext x; simp [posS, val, h, hlt.le]
        have h2 : posS (d := d) (-v.1) = Set.univ := by
          ext x
          simp only [posS, Set.mem_setOf_eq, val_neg, Set.mem_univ, iff_true]
          simp [val, h, hlt]
        rw [h1, h2, VectorMeasure.empty] at hb
        exact hb.symm
      · have h1 : posS (d := d) v.1 = Set.univ := by
          ext x; simp [posS, val, h, hgt]
        have h2 : posS (d := d) (-v.1) = ∅ := by
          ext x
          simp only [posS, Set.mem_setOf_eq, val_neg, Set.mem_empty_iff_false, iff_false, not_lt]
          simp [val, h, hgt.le]
        rw [h1, h2, VectorMeasure.empty] at hb
        exact hb
    apply hne
    refine VectorMeasure.ext fun A hA => ?_
    have h1 : s ⟨0, hn⟩ A + s ⟨0, hn⟩ Aᶜ = s ⟨0, hn⟩ Set.univ := by
      rw [← VectorMeasure.of_union disjoint_compl_right hA hA.compl, Set.union_compl_self]
    have h2 := hpos A hA
    have h3 := hpos Aᶜ hA.compl
    rw [huniv] at h1
    change s ⟨0, hn⟩ A = 0
    linarith
  refine ⟨⟨tl v.1, -(v.1 0), htl⟩, fun i => ?_⟩
  have h1 : Hyp.pos ⟨tl v.1, -(v.1 0), htl⟩ = posS v.1 := by
    ext x
    simp only [Hyp.pos, posS, val, Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  have h2 : Hyp.neg ⟨tl v.1, -(v.1 0), htl⟩ = posS (-v.1) := by
    ext x
    simp only [Hyp.neg, posS, Set.mem_setOf_eq, val_neg]
    simp only [val]
    constructor <;> intro h <;> linarith
  unfold Bisects
  rw [h1, h2]
  exact hbis i

end SepMeasures
end

theorem solution : type_of% @SepMeasures.chk_lemma_2_3 := @SepMeasures.chk_lemma_2_3
