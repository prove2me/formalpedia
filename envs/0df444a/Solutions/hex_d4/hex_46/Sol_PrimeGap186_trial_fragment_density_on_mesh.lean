-- Prove2me | solution 1 for PrimeGap186.trial_fragment_density_on_mesh
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:56:06.838502+00:00
-- url     : https://prove2.me/submissions/98337aa7-3130-4a6c-9c1b-4519767da763
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_f9.hex_43.Thm_PrimeGap186_renewal_to_dickman
import Theorems.hex_87.hex_2f.Thm_PrimeGap186_trial_fragment_cutoff_normalization
import Theorems.hex_6a.hex_da.Thm_PrimeGap186_trial_fragment_renewal_identity
import Theorems.hex_04.hex_4c.Thm_PrimeGap186_trial_cap_inactive_below
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace PrimeGap186
namespace CapGrid

private theorem finiteProductLaw (μ : ℤ → Measure (FiniteMeasure ℝ)) :
    IsFiniteMeasure (Measure.infinitePi μ) := by
  by_cases h : ∀ i, IsProbabilityMeasure (μ i)
  · let : ∀ i, IsProbabilityMeasure (μ i) := h
    infer_instance
  · rw [Measure.infinitePi, dif_neg h]
    infer_instance

theorem finiteLaw : IsFiniteMeasure trialPhysicalMeasure := by
  let := finiteProductLaw (fun k : ℤ => finitePoissonLaw (cappedDyadicIntensity (trialLargestCap : ℝ) k))
  unfold trialPhysicalMeasure fragmentLaw
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

attribute [local instance] finiteLaw

end CapGrid
namespace MeshLaw
attribute [local instance] CapGrid.finiteLaw
abbrev A := FiniteMeasure ℝ
def below (k : ℕ) (u : ℝ) : Set A :=
  {x | (x.mass : ℝ) / (trialMesh : ℝ) < u ∧
        (x : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0}
def dist (k : ℕ) (u : ℝ) := (trialPhysicalMeasure (below k u)).toReal / (trialMesh:ℝ)
lemma pos : 0 < (trialMesh:ℝ) := by norm_num [trialMesh]
lemma ms (k : ℕ) (u : ℝ) : MeasurableSet (below k u) := by
  have mass : Measurable (fun x : A => (x.mass : ℝ)) := by
    have e : (fun x : A => (x.mass : ℝ)) =
        fun x : A => ((x : Measure ℝ) Set.univ).toReal := by
      funext x
      rw [← FiniteMeasure.ennreal_mass]
      rfl
    rw [e]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).ennreal_toReal
  exact (measurableSet_lt (mass.div_const (trialMesh:ℝ)) measurable_const).inter
    (measurableSet_eq_fun ((Measure.measurable_coe measurableSet_Ioi).comp
      measurable_subtype_coe) measurable_const)
lemma sub (k : ℕ) {a b : ℝ} (h : a ≤ b) : below k a ⊆ below k b :=
  fun _ hx => ⟨hx.1.trans_le h, hx.2⟩
lemma mono (k : ℕ) : Monotone (dist k) := by
  intro a b hab
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (sub k hab))) pos.le
lemma zero (k : ℕ) (u : ℝ) (hu : u ≤ 0) : dist k u = 0 := by
  have e : below k u = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact (not_lt_of_ge (le_trans hu (div_nonneg (show 0 ≤ (x.mass : ℝ) by positivity) pos.le))) hx.1
  simp [dist,e]
lemma diff (k j : ℕ) :
    (trialPhysicalMeasure {x : A | trialCellIndex x = j ∧
      (x : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0}).toReal =
    (trialMesh:ℝ) * (dist k ((j:ℝ)+1) - dist k j) := by
  have e : {x : A | trialCellIndex x = j ∧
      (x : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0} =
      below k ((j:ℝ)+1) \ below k j := by
    ext x
    simp only [Set.mem_setOf, Set.mem_sdiff, below, trialCellIndex,
      Nat.floor_eq_iff (div_nonneg (show 0 ≤ (x.mass:ℝ) by positivity) pos.le)]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨⟨b,c⟩,fun h => (not_lt_of_ge a) h.1⟩
    · rintro ⟨⟨a,b⟩,h⟩
      exact ⟨⟨le_of_not_gt (fun hl => h ⟨hl,b⟩),a⟩,b⟩
  rw [e]
  unfold dist
  rw [← sub_div,  mul_div_cancel₀ _ pos.ne']
  exact measureReal_sdiff (sub k (by linarith : (j:ℝ) ≤ j+1)) (ms k _)
end MeshLaw
end PrimeGap186

end

open PrimeGap186 MeasureTheory
theorem solution :
    let W := fun (k : ℕ) (j : Fin 98264) =>
      if j.val < k then (trialPhysicalMeasure {x | trialCellIndex x = j.val}).toReal else
      (trialPhysicalMeasure {x : FiniteMeasure ℝ | trialCellIndex x = j.val ∧
        (x : Measure ℝ) (Set.Ioi ((k : ℝ) * (trialMesh : ℝ))) = 0}).toReal
    ∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∃ ρ : ℝ → ℝ,
      (∀ x ∈ Set.Icc (0:ℝ) (k:ℝ), ρ x = 1) ∧
      (∀ a b : ℝ, (k:ℝ) ≤ a → a ≤ b → b ≤ 3*(k:ℝ) →
        ρ b = ρ a - ∫ u in a..b, ρ (u-k) / u) ∧
      ∀ j : Fin 98264, W k j = (trialMesh : ℝ) *
        ∫ x in (j.val:ℝ)..(j.val:ℝ)+1, ρ x := by
  intro W k hk
  have hp : (0:ℝ) < k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact_mod_cast (show 0 < k by omega)
  obtain ⟨ρ,_,hb,hd,hi⟩ := renewal_to_dickman k hp (MeshLaw.dist k)
    (MeshLaw.mono k) (MeshLaw.zero k) (trial_fragment_cutoff_normalization k hk)
    (trial_fragment_renewal_identity k hk)
  refine ⟨ρ, fun x hx => hb x hx.2, fun a b ha hab _ => hd a b ha hab, ?_⟩
  intro j
  rw [← hi (j.val:ℝ) ((j.val:ℝ)+1) (Nat.cast_nonneg _) (by linarith)]
  rw [← MeshLaw.diff]
  dsimp only [W]
  split_ifs with h
  · rw [trial_cap_inactive_below j.val k h]
  · rfl
