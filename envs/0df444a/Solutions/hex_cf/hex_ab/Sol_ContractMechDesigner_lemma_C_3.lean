-- Prove2me | solution 1 for ContractMechDesigner.lemma_C_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:16:58.648371+00:00
-- url     : https://prove2.me/submissions/291b8dfc-9eab-425e-a30e-d0b248c255b0

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model

open MeasureTheory ProbabilityTheory Set

namespace CMDAux

/-- Support of a pushforward along a homeomorphism. -/
theorem mem_support_map_homeomorph (μ : Measure ℝ) (e : ℝ ≃ₜ ℝ) (x : ℝ) :
    x ∈ (μ.map e).support ↔ e.symm x ∈ μ.support := by
  have hmap : μ.map e = μ.map e.toMeasurableEquiv := rfl
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall, hmap]
  constructor
  · intro h V hV
    have hU : e.symm ⁻¹' V ∈ nhds x := e.symm.continuous.continuousAt.preimage_mem_nhds hV
    have := h _ hU
    rw [MeasurableEquiv.map_apply] at this
    have hpre : (e.toMeasurableEquiv : ℝ → ℝ) ⁻¹' (e.symm ⁻¹' V) = V := by
      ext y; simp
    rwa [hpre] at this
  · intro h U hU
    rw [MeasurableEquiv.map_apply]
    apply h
    have : (e.toMeasurableEquiv : ℝ → ℝ) ⁻¹' U = e ⁻¹' U := rfl
    rw [this]
    apply e.continuous.continuousAt.preimage_mem_nhds
    simpa using hU

/-- The map `c ↦ a - c` as a homeomorphism (its own inverse). -/
def negShift (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun c := a - c
  invFun c := a - c
  left_inv c := by simp
  right_inv c := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem mem_support_map_negShift (μ : Measure ℝ) (a x : ℝ) :
    x ∈ (μ.map fun c => a - c).support ↔ a - x ∈ μ.support := by
  have : (fun c => a - c) = (negShift a : ℝ → ℝ) := rfl
  rw [this, mem_support_map_homeomorph]
  rfl

/-- The map `c ↦ (a j - c j)_j` as a homeomorphism of `Fin n → ℝ`. -/
def negShiftPi {n : ℕ} (a : Fin n → ℝ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  Homeomorph.piCongrRight fun j => negShift (a j)

theorem negShiftPi_apply {n : ℕ} (a c : Fin n → ℝ) :
    (negShiftPi a : (Fin n → ℝ) → (Fin n → ℝ)) c = fun j => a j - c j := rfl

theorem pi_map_negShift {n : ℕ} (G : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (G i)]
    (a : Fin n → ℝ) :
    Measure.pi (fun j => (G j).map fun c => a j - c) =
      (Measure.pi G).map fun c => fun j => a j - c j := by
  rw [Measure.pi_map_pi (fun i => by fun_prop)]

theorem integral_pi_negShift {n : ℕ} (G : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (G i)]
    (a : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    ∫ v, f v ∂(Measure.pi fun j => (G j).map fun c => a j - c) =
      ∫ c, f (fun j => a j - c j) ∂(Measure.pi G) := by
  rw [pi_map_negShift]
  have : (fun c : Fin n → ℝ => fun j => a j - c j) = (negShiftPi a : (Fin n → ℝ) → (Fin n → ℝ)) :=
    rfl
  rw [this, (negShiftPi a).isClosedEmbedding.integral_map]
  rfl

end CMDAux

open CMDAux ContractMechDesigner in
theorem solution {n m : ℕ} (I : ContractMechDesigner.Instance n m) (t : Fin m → ℝ)
    (ht : ContractMechDesigner.IsContract t) :
    -- 1. mechanism → auction
    (∀ M : ContractMechDesigner.Mechanism n, ContractMechDesigner.IsDSIC (ContractMechDesigner.typeSpace I) M → Measurable M.x → Measurable M.p →
      ContractMechDesigner.IsAuctionDSIC (fun i => (ContractMechDesigner.contractedLaw I t i).support)
          { x := fun v => M.x (fun j => ContractMechDesigner.payment I t j - v j),
            p := fun v i => ContractMechDesigner.payment I t i * M.x (fun j => ContractMechDesigner.payment I t j - v j) i -
              M.p (fun j => ContractMechDesigner.payment I t j - v j) i } ∧
        ContractMechDesigner.auctionRevenue (ContractMechDesigner.contractedLaw I t)
          { x := fun v => M.x (fun j => ContractMechDesigner.payment I t j - v j),
            p := fun v i => ContractMechDesigner.payment I t i * M.x (fun j => ContractMechDesigner.payment I t j - v j) i -
              M.p (fun j => ContractMechDesigner.payment I t j - v j) i } = ContractMechDesigner.intermediaryUtility I t M) ∧
    -- 2. auction → mechanism
    (∀ A : ContractMechDesigner.Mechanism n, ContractMechDesigner.IsAuctionDSIC (fun i => (ContractMechDesigner.contractedLaw I t i).support) A →
      Measurable A.x → Measurable A.p →
      ContractMechDesigner.IsDSIC (ContractMechDesigner.typeSpace I)
          { x := fun c => A.x (fun j => ContractMechDesigner.payment I t j - c j),
            p := fun c i => ContractMechDesigner.payment I t i * A.x (fun j => ContractMechDesigner.payment I t j - c j) i -
              A.p (fun j => ContractMechDesigner.payment I t j - c j) i } ∧
        ContractMechDesigner.intermediaryUtility I t
          { x := fun c => A.x (fun j => ContractMechDesigner.payment I t j - c j),
            p := fun c i => ContractMechDesigner.payment I t i * A.x (fun j => ContractMechDesigner.payment I t j - c j) i -
              A.p (fun j => ContractMechDesigner.payment I t j - c j) i } = ContractMechDesigner.auctionRevenue (ContractMechDesigner.contractedLaw I t) A) ∧
    -- 3. the CDF of the contracted contribution
    (∀ i z, cdf (ContractMechDesigner.contractedLaw I t i) z = cdf (ContractMechDesigner.contribLaw I i) (ContractMechDesigner.principalShare I t i + z)) := by
  set pay := payment I t with hpay
  have hsupp : ∀ j x, x ∈ (contractedLaw I t j).support ↔ pay j - x ∈ typeSpace I j := by
    intro j x
    exact mem_support_map_negShift (I.G j) (pay j) x
  have hcl : ∀ j, contractedLaw I t j = (I.G j).map fun c => pay j - c := fun j => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro M hM _ _
    refine ⟨?_, ?_⟩
    · intro v hv i v' hv'
      have hc : ∀ j, pay j - v j ∈ typeSpace I j := fun j => (hsupp j (v j)).1 (hv j)
      have hc' : pay i - v' ∈ typeSpace I i := (hsupp i v').1 hv'
      have key := hM (fun j => pay j - v j) hc i (pay i - v') hc'
      have hupd : (fun j => pay j - Function.update v i v' j) =
          Function.update (fun j => pay j - v j) i (pay i - v') := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      simp only [agentUtility] at key
      simp only [hupd]
      nlinarith [key]
    · simp only [auctionRevenue, intermediaryUtility, costLaw]
      rw [show Measure.pi (contractedLaw I t) = Measure.pi (fun j => (I.G j).map fun c => pay j - c)
        from rfl, integral_pi_negShift]
      congr 1
      funext c
      simp only [sub_sub_cancel, hpay]
  · intro A hA _ _
    refine ⟨?_, ?_⟩
    · intro c hc i c' hc'
      have hv : ∀ j, pay j - c j ∈ (contractedLaw I t j).support := fun j =>
        (hsupp j _).2 (by simpa using hc j)
      have hv' : pay i - c' ∈ (contractedLaw I t i).support := (hsupp i _).2 (by simpa using hc')
      have key := hA (fun j => pay j - c j) hv i (pay i - c') hv'
      have hupd : (fun j => pay j - Function.update c i c' j) =
          Function.update (fun j => pay j - c j) i (pay i - c') := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      simp only [agentUtility]
      simp only [hupd]
      nlinarith [key]
    · simp only [auctionRevenue, intermediaryUtility, costLaw]
      rw [show Measure.pi (contractedLaw I t) = Measure.pi (fun j => (I.G j).map fun c => pay j - c)
        from rfl, integral_pi_negShift]
      congr 1
      funext c
      simp only [hpay]
      exact Finset.sum_congr rfl fun i _ => by ring
  · intro i z
    have hshare : principalShare I t i = reward I i - pay i := by
      simp only [principalShare, reward, hpay, payment, sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [cdf_eq_real, cdf_eq_real, hcl, contribLaw, Measure.real, Measure.real,
      Measure.map_apply (by fun_prop) measurableSet_Iic,
      Measure.map_apply (by fun_prop) measurableSet_Iic, hshare]
    congr 2
    ext c
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
