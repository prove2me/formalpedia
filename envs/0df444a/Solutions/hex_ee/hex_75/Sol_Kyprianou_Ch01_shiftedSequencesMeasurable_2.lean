-- Prove2me | solution 2 for Kyprianou.Ch01.shiftedSequencesMeasurable
-- status  : ACCEPTED   (disprove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:44:09.844482+00:00
-- url     : https://prove2.me/submissions/f5cbc065-09a3-4940-a4cf-5c0b4c6b5552

import Mathlib
import Definitions.hex_4a.hex_16.Def_Kyprianou_Ch01_BranchingClocks
import Definitions.hex_f3.hex_36.Def_Kyprianou_Ch01_LampertiInverse
import Definitions.hex_c8.hex_3e.Def_Kyprianou_Ch01_BranchingGenerator
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set
open scoped NNReal ENNReal
set_option autoImplicit false

namespace DSCE
open Classical

def B2 : Type := Bool
instance mB2 : MeasurableSpace B2 := ⊥

abbrev Ω0 := (ℝ × ℝ) × B2

lemma prod_eq_comap : (inferInstance : MeasurableSpace Ω0) =
    MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (ℝ × ℝ)) := by
  show MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd mB2 = _
  rw [show mB2 = ⊥ from rfl, MeasurableSpace.comap_bot, sup_bot_eq]

lemma meas_invariant (S : Set Ω0) (hS : MeasurableSet S) (x : ℝ × ℝ) (b b' : B2) :
    (x, b) ∈ S → (x, b') ∈ S := by
  have hS' : MeasurableSet[MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (ℝ × ℝ))] S := by
    rw [← prod_eq_comap]; exact hS
  obtain ⟨T, -, hT⟩ := hS'
  intro h
  rw [← hT] at h ⊢
  exact h

def tt : B2 := (true : Bool)
def ff : B2 := (false : Bool)

def M : Set Ω0 := {p | p.1.2 = 0 ∧ p.2 = tt}

lemma M_not_meas : ¬ MeasurableSet M := by
  intro h
  have := meas_invariant M h ((0 : ℝ), (0 : ℝ)) tt ff ⟨rfl, rfl⟩
  exact Bool.false_ne_true this.2

noncomputable def law : Measure (ℝ × ℝ) := (expMeasure ((1 : ℝ≥0) : ℝ)).prod (Measure.dirac (-1 : ℝ))

noncomputable def Q0 : Measure Ω0 := law.prod (Measure.dirac tt)

instance : IsProbabilityMeasure (expMeasure ((1 : ℝ≥0) : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

instance : IsProbabilityMeasure law := by unfold law; infer_instance
instance : IsProbabilityMeasure Q0 := by unfold Q0; infer_instance

lemma M_null : Q0 M = 0 := by
  apply measure_mono_null (t := (univ ×ˢ ({0} : Set ℝ)) ×ˢ (univ : Set B2))
  · rintro p ⟨h1, -⟩; exact ⟨⟨trivial, h1⟩, trivial⟩
  · unfold Q0 law
    rw [Measure.prod_prod, Measure.prod_prod]
    simp

noncomputable def A : ℕ → Ω0 → ℝ := fun n w =>
  if n = 0 then w.1.1 else if n = 1 then M.indicator 1 w else 0
noncomputable def Mk : ℕ → Ω0 → ℝ := fun n w => if n = 0 then w.1.2 else 0

lemma head_eq : (fun w => (A 0 w, Mk 0 w)) = Prod.fst := by
  funext w; simp [A, Mk]

lemma A1_not_meas : ¬ Measurable (A 1) := by
  intro h
  apply M_not_meas
  have := h (measurableSet_singleton (1 : ℝ))
  convert this using 1
  ext w
  by_cases hw : w ∈ M <;> simp [A, hw]

noncomputable def g : Ω0 → (ℕ → ℝ) × (ℕ → ℝ) :=
  fun w => ((fun n : ℕ => A (n + 1) w), (fun n : ℕ => Mk (n + 1) w))

noncomputable def g1 : (ℕ → ℝ) × (ℕ → ℝ) := (fun n => if n = 0 then 1 else 0, fun _ => 0)
noncomputable def g0 : (ℕ → ℝ) × (ℕ → ℝ) := (fun _ => 0, fun _ => 0)

lemma g_eq (w : Ω0) : g w = if w ∈ M then g1 else g0 := by
  by_cases hw : w ∈ M
  · simp only [hw, if_true, g, g1, A, Mk]
    ext n <;> simp [hw]
  · simp only [hw, if_false, g, g0, A, Mk]
    ext n <;> simp [hw]

lemma indep0 (s : Set (ℝ × ℝ)) (t : Set ((ℕ → ℝ) × (ℕ → ℝ))) :
    Q0 (Prod.fst ⁻¹' s ∩ g ⁻¹' t) = Q0 (Prod.fst ⁻¹' s) * Q0 (g ⁻¹' t) := by
  have hpre : g ⁻¹' t = if g1 ∈ t then (if g0 ∈ t then univ else M) else
      (if g0 ∈ t then Mᶜ else ∅) := by
    ext w
    rw [mem_preimage, g_eq]
    by_cases hw : w ∈ M <;> by_cases h1 : g1 ∈ t <;> by_cases h0 : g0 ∈ t <;> simp [hw, h1, h0]
  have hMc : Q0 Mᶜ = 1 := by
    rw [compl_eq_univ_diff, measure_diff_null M_null, measure_univ]
  rw [hpre]
  by_cases h1 : g1 ∈ t <;> by_cases h0 : g0 ∈ t <;> simp only [h1, h0, if_true, if_false]
  · rw [inter_univ, measure_univ, mul_one]
  · rw [M_null, mul_zero]; exact measure_mono_null inter_subset_right M_null
  · rw [hMc, mul_one, ← diff_eq, measure_diff_null M_null]
  · rw [inter_empty, measure_empty, mul_zero]

end DSCE

namespace DSCE

universe u

lemma transfer :
    let e : ULift.{u} Ω0 ≃ᵐ Ω0 := MeasurableEquiv.ulift
    let Q : Measure (ULift.{u} Ω0) := Q0.map e.symm
    IsProbabilityMeasure Q ∧
    HasLaw (fun w => (A 0 (e w), Mk 0 (e w))) ((expMeasure ((1 : ℝ≥0) : ℝ)).prod (Measure.dirac (-1 : ℝ))) Q ∧
    IndepFun (fun w => (A 0 (e w), Mk 0 (e w)))
      (fun w => ((fun n : ℕ => A (n + 1) (e w)), (fun n : ℕ => Mk (n + 1) (e w)))) Q ∧
    ¬ Measurable (fun w => A 1 (e w)) := by
  intro e Q
  have hQ : ∀ X : Set (ULift.{u} Ω0), Q X = Q0 (e.symm ⁻¹' X) := fun X => e.symm.map_apply X
  have hhead : (fun w => (A 0 (e w), Mk 0 (e w))) = Prod.fst ∘ e := by
    funext w; exact congrFun head_eq (e w)
  refine ⟨Measure.isProbabilityMeasure_map e.symm.measurable.aemeasurable, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hhead]; exact (measurable_fst.comp e.measurable).aemeasurable
  · rw [hhead, Measure.map_map (measurable_fst.comp e.measurable) e.symm.measurable]
    have : (Prod.fst ∘ e) ∘ e.symm = Prod.fst := by
      funext x; simp
    rw [this]
    unfold Q0
    rw [Measure.map_fst_prod]; simp [law]
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    rw [hQ, hQ, hQ]
    have e1 : e.symm ⁻¹' ((fun w => (A 0 (e w), Mk 0 (e w))) ⁻¹' s ∩
        (fun w => ((fun n : ℕ => A (n + 1) (e w)), (fun n : ℕ => Mk (n + 1) (e w)))) ⁻¹' t) =
        Prod.fst ⁻¹' s ∩ g ⁻¹' t := by
      ext x; simp only [mem_preimage, mem_inter_iff, MeasurableEquiv.apply_symm_apply, g]
      rw [show (A 0 x, Mk 0 x) = x.1 from congrFun head_eq x]
    have e2 : e.symm ⁻¹' ((fun w => (A 0 (e w), Mk 0 (e w))) ⁻¹' s) = Prod.fst ⁻¹' s := by
      ext x; simp only [mem_preimage, MeasurableEquiv.apply_symm_apply]
      rw [show (A 0 x, Mk 0 x) = x.1 from congrFun head_eq x]
    have e3 : e.symm ⁻¹' ((fun w => ((fun n : ℕ => A (n + 1) (e w)), (fun n : ℕ => Mk (n + 1) (e w)))) ⁻¹' t)
        = g ⁻¹' t := by
      ext x; simp only [mem_preimage, MeasurableEquiv.apply_symm_apply, g]
    rw [e1, e2, e3]
    exact indep0 s t
  · intro hm
    apply A1_not_meas
    have : A 1 = (fun w => A 1 (e w)) ∘ e.symm := by funext x; simp
    rw [this]; exact hm.comp e.symm.measurable

end DSCE


theorem solution : ¬ (∀
    {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (rate : ℝ≥0) (hrate : 0 < rate)
    (offspring : PMF ℕ) (hNoZeroJumps : offspring 1 = 0)
    (arrival marks : ℕ → Ω → ℝ)
    (jumpLaw : Measure ℝ) [IsProbabilityMeasure jumpLaw]
    (hSupport : jumpLaw
      {x : ℝ | ∃ k : ℕ, x = (k : ℝ) - 1} = 1)
    (hHeadLaw : HasLaw (fun w => (arrival 0 w, marks 0 w))
      ((expMeasure rate).prod jumpLaw) Q)
    (hHeadTailIndependent : IndepFun
      (fun w => (arrival 0 w, marks 0 w))
      (fun w => ((fun n : ℕ => arrival (n + 1) w),
                 (fun n : ℕ => marks (n + 1) w))) Q)
    (y : ℕ) (hy : 0 < y) (t : ℝ≥0) (ht : 0 < t) (k j : ℕ),
    (∀ n : ℕ, Measurable (fun w => arrival (n + 1) w)) ∧
      ∀ n : ℕ, Measurable (fun w => marks (n + 1) w)) := by
  intro h
  obtain ⟨hP, hLaw, hInd, hNM⟩ := DSCE.transfer
  have hsupp : (Measure.dirac (-1 : ℝ)) {x : ℝ | ∃ k : ℕ, x = (k : ℝ) - 1} = 1 :=
    Measure.dirac_apply_of_mem ⟨0, by norm_num⟩
  have hoff : (PMF.pure (0 : ℕ)) 1 = 0 := by simp [PMF.pure_apply]
  have := @h _ _ _ hP 1 one_pos (PMF.pure 0) hoff (fun n w => DSCE.A n (MeasurableEquiv.ulift w))
    (fun n w => DSCE.Mk n (MeasurableEquiv.ulift w)) (Measure.dirac (-1 : ℝ)) _ hsupp hLaw hInd
    1 one_pos 1 one_pos 0 0
  exact hNM (this.1 0)
