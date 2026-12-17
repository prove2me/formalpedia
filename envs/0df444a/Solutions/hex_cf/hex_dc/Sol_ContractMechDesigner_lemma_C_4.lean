-- Prove2me | solution 1 for ContractMechDesigner.lemma_C_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:22:13.471136+00:00
-- url     : https://prove2.me/submissions/578bdb06-de62-4f14-a703-117208b07a4f

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism

open MeasureTheory ProbabilityTheory Set ContractMechDesigner

namespace CMDAux

/-- The translation `w ↦ w + a` as a homeomorphism. -/
def addShift (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun w := w + a
  invFun w := w - a
  left_inv w := by simp
  right_inv w := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem mem_support_map_add (μ : Measure ℝ) (a z : ℝ) :
    z ∈ (μ.map fun w => w + a).support ↔ z - a ∈ μ.support := by
  have hmap : μ.map (fun w => w + a) = μ.map (addShift a).toMeasurableEquiv := rfl
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall, hmap]
  have hcont1 : Continuous fun w : ℝ => w + a := by fun_prop
  have hcont2 : Continuous fun w : ℝ => w - a := by fun_prop
  constructor
  · intro h V hV
    have hU : (fun w => w - a) ⁻¹' V ∈ nhds z := hcont2.continuousAt.preimage_mem_nhds hV
    have := h _ hU
    rw [MeasurableEquiv.map_apply] at this
    have hpre : ((addShift a).toMeasurableEquiv : ℝ → ℝ) ⁻¹' ((fun w => w - a) ⁻¹' V) = V := by
      ext y; simp [addShift]
    rwa [hpre] at this
  · intro h U hU
    rw [MeasurableEquiv.map_apply]
    apply h
    have : ((addShift a).toMeasurableEquiv : ℝ → ℝ) ⁻¹' U = (fun w => w + a) ⁻¹' U := rfl
    rw [this]
    apply hcont1.continuousAt.preimage_mem_nhds
    simpa using hU

instance isProbabilityMeasure_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsProbabilityMeasure (μ.map fun w => w + a) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem cdf_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    cdf (μ.map fun w => w + a) z = cdf μ (z - a) := by
  rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext w; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith

theorem cdf_map_add_fun (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    (cdf (μ.map fun w => w + a) : ℝ → ℝ) = fun z => cdf μ (z - a) := by
  funext z; exact cdf_map_add μ a z

theorem density_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    density (μ.map fun w => w + a) z = density μ (z - a) := by
  unfold density
  rw [cdf_map_add_fun, derivWithin_comp_sub_const]
  congr 1
  ext y
  simp only [Set.mem_vadd_set, mem_Ici, vadd_eq_add]
  constructor
  · rintro ⟨x, hx, rfl⟩; linarith
  · intro hy; exact ⟨y + a, by linarith, by ring⟩

theorem virtualValue_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    virtualValue (μ.map fun w => w + a) z = virtualValue μ (z - a) + a := by
  unfold virtualValue
  rw [density_map_add, cdf_map_add]
  ring

theorem hazardRate_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    hazardRate (μ.map fun w => w + a) z = hazardRate μ (z - a) := by
  unfold hazardRate
  rw [density_map_add, cdf_map_add]

theorem mem_vvDomain_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    z ∈ vvDomain (μ.map fun w => w + a) ↔ z - a ∈ vvDomain μ := by
  simp only [vvDomain, mem_setOf_eq, mem_support_map_add, cdf_map_add, density_map_add]

theorem survival_map_add (μ : Measure ℝ) (a p : ℝ) :
    survival (μ.map fun w => w + a) p = survival μ (p - a) := by
  unfold survival
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
  congr 2
  ext w; simp only [mem_preimage, mem_Ici]; constructor <;> intro h <;> linarith

theorem isRegular_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsRegular (μ.map fun w => w + a) ↔ IsRegular μ := by
  -- reduce both directions to a single implication applied with `a` and `-a`
  have key : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ),
      IsRegular ν → IsRegular (ν.map fun w => w + b) := by
    intro ν _ b ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [mem_vvDomain_map_add] at hx hy
      rw [virtualValue_map_add, virtualValue_map_add]
      have := h1 hx hy (by linarith)
      linarith
    · intro z hz hzv y hy
      rw [mem_support_map_add] at hz hy
      rw [mem_vvDomain_map_add] at hzv
      have := h2 _ hz hzv _ hy
      linarith
  constructor
  · intro h
    have h' := key _ (-a) h
    have e : ((μ.map fun w => w + a).map fun w => w + -a) = μ := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have : ((fun w : ℝ => w + -a) ∘ fun w => w + a) = id := by funext w; simp
      rw [this, Measure.map_id]
    rwa [e] at h'
  · exact key μ a

theorem isMHR_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsMHR (μ.map fun w => w + a) ↔ IsMHR μ := by
  have key : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ),
      IsMHR ν → IsMHR (ν.map fun w => w + b) := by
    intro ν _ b h x hx y hy hxy
    simp only [mem_setOf_eq, mem_support_map_add, cdf_map_add] at hx hy
    rw [hazardRate_map_add, hazardRate_map_add]
    exact h hx hy (by linarith)
  constructor
  · intro h
    have h' := key _ (-a) h
    have e : ((μ.map fun w => w + a).map fun w => w + -a) = μ := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have : ((fun w : ℝ => w + -a) ∘ fun w => w + a) = id := by funext w; simp
      rw [this, Measure.map_id]
    rwa [e] at h'
  · exact key μ a

/-- The contracted law is the contribution law translated by `⟨t, γ_i⟩ − r_i`. -/
theorem contractedLaw_eq_map {n m : ℕ} (I : Instance n m) (t : Fin m → ℝ) (i : Fin n) :
    contractedLaw I t i = (contribLaw I i).map fun w => w + (payment I t i - reward I i) := by
  unfold contractedLaw contribLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext c
  simp only [Function.comp]
  ring

end CMDAux

open CMDAux ContractMechDesigner in
theorem solution {n m : ℕ} (I : ContractMechDesigner.Instance n m) (t : Fin m → ℝ)
    (ht : ContractMechDesigner.IsContract t) (i : Fin n) :
    (ContractMechDesigner.IsRegular (ContractMechDesigner.contractedLaw I t i) ↔
        ContractMechDesigner.IsRegular (ContractMechDesigner.contribLaw I i)) ∧
      (ContractMechDesigner.IsMHR (ContractMechDesigner.contractedLaw I t i) ↔
        ContractMechDesigner.IsMHR (ContractMechDesigner.contribLaw I i)) := by
  rw [contractedLaw_eq_map]
  exact ⟨isRegular_map_add _ _, isMHR_map_add _ _⟩
