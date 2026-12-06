-- Prove2me | solution 1 for MWMSLagrange.ub_cost_eq_lagrangian
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:05:03.923958+00:00
-- url     : https://prove2.me/submissions/e2526ab7-c11d-47ca-8459-621192db5726

import Mathlib
import Definitions.hex_4a.hex_cf.Def_MWMSLagrange_Instance
import Definitions.hex_65.hex_64.Def_MWMSLagrange_Instance_Valid
import Definitions.hex_d5.hex_b0.Def_MWMSLagrange_Vstar
import Definitions.hex_4d.hex_0c.Def_MWMSLagrange_Vlam
import Definitions.hex_96.hex_a7.Def_MWMSLagrange_IsAllocation
import Definitions.hex_80.hex_87.Def_MWMSLagrange_bsShip
import Definitions.hex_8f.hex_4a.Def_MWMSLagrange_ubCost
import Definitions.hex_1f.hex_97.Def_MWMSLagrange_CompSlack
open MeasureTheory MWMSLagrange

lemma wd_swap {M N : ℕ} (I : Instance M N) (f : Fin N → Fin M → ℝ) :
    ∑ i, ∑ j ∈ I.Mset i, f i j = ∑ j, ∑ i ∈ I.Nset j, f i j := by
  simp only [Instance.Mset, Instance.Nset, Finset.sum_filter]
  exact Finset.sum_comm

lemma wd_rel_eq {M N T : ℕ} (I : Instance M N) (μ : Fin N → Fin T → Measure ℝ)
    (lam : Fin M → ℝ) (z : Fin T → (Fin N × Fin T → ℝ) → Fin N → Fin M → ℝ) :
    relaxedCost I μ lam z = cost I μ z
      + ∑ j, lam j * (∑ i ∈ I.Nset j, ∑ t : Fin T, (∫ ω, z t ω i j ∂demandMeasure μ) - I.C j) := by
  set E : Fin N → Fin M → Fin T → ℝ := fun i j t => ∫ ω, z t ω i j ∂demandMeasure μ with hE
  have hkey : ∑ i, ∑ t : Fin T, ∑ j ∈ I.Mset i, I.w j * E i j t
      = ∑ j, I.w j * ∑ i ∈ I.Nset j, ∑ t : Fin T, E i j t := by
    have := wd_swap I (fun i j => I.w j * ∑ t : Fin T, E i j t)
    simp only [Finset.mul_sum] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_comm
  unfold relaxedCost cost
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, add_sub_assoc', Finset.sum_add_distrib] at hkey ⊢
  rw [hkey]
  ring

lemma wd_bound {M N T : ℕ} (I : Instance M N) (π : FeasiblePolicy I T) (t : Fin T)
    (ω : Fin N × Fin T → ℝ) (i : Fin N) (j : Fin M) : π.z t ω i j ≤ I.C j := by
  have hnn := π.isPolicy.2.2.1
  by_cases h : I.adj i j = true
  · have hi : i ∈ I.Nset j := by simp [Instance.Nset, h]
    calc π.z t ω i j ≤ ∑ s, π.z s ω i j :=
          Finset.single_le_sum (fun s _ => hnn s ω i j) (Finset.mem_univ t)
      _ ≤ ∑ i' ∈ I.Nset j, ∑ s, π.z s ω i' j :=
          Finset.single_le_sum (f := fun i' => ∑ s, π.z s ω i' j)
            (fun i' _ => Finset.sum_nonneg fun s _ => hnn s ω i' j) hi
      _ ≤ I.C j := π.feasible ω j
  · have h0 := π.isPolicy.2.2.2 t ω i j (by simpa using h)
    rw [h0]
    calc (0 : ℝ) ≤ ∑ i' ∈ I.Nset j, ∑ s, π.z s ω i' j :=
          Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun s _ => hnn s ω i' j
      _ ≤ I.C j := π.feasible ω j

theorem wd_weak_duality {M N T : ℕ} (I : Instance M N) (hI : I.Valid) (Dbar : ℝ) (hD : 0 < Dbar)
    (μ : Fin N → Fin T → Measure ℝ) [∀ i t, IsProbabilityMeasure (μ i t)]
    (hμ : ∀ i t, μ i t (Set.Icc 0 Dbar) = 1)
    (lam : Fin M → ℝ) (hlam : 0 ≤ lam) :
    Vlam I μ lam ≤ ((Vstar I μ : ℝ) : EReal) := by
  have : IsProbabilityMeasure (demandMeasure μ) := by unfold demandMeasure; infer_instance
  have hP : ∀ π : FeasiblePolicy I T, Vlam I μ lam ≤ ((cost I μ π.z : ℝ) : EReal) := by
    intro π
    have hnn := π.isPolicy.2.2.1
    have hint : ∀ t i j, Integrable (fun ω => π.z t ω i j) (demandMeasure μ) := by
      intro t i j
      refine Integrable.of_bound (C := I.C j)
        (π.isPolicy.1 t i j).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn t ω i j)]
      exact wd_bound I π t ω i j
    have hS : ∀ j, ∑ i ∈ I.Nset j, ∑ t : Fin T, (∫ ω, π.z t ω i j ∂demandMeasure μ) ≤ I.C j := by
      intro j
      have heq : ∑ i ∈ I.Nset j, ∑ t : Fin T, (∫ ω, π.z t ω i j ∂demandMeasure μ)
          = ∫ ω, ∑ i ∈ I.Nset j, ∑ t : Fin T, π.z t ω i j ∂demandMeasure μ := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => hint t i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun t _ => hint t i j]
      rw [heq]
      calc (∫ ω, ∑ i ∈ I.Nset j, ∑ t : Fin T, π.z t ω i j ∂demandMeasure μ)
          ≤ ∫ _ω, I.C j ∂demandMeasure μ :=
            integral_mono (integrable_finsetSum _ fun i _ => integrable_finsetSum _
              fun t _ => hint t i j) (integrable_const _) fun ω => π.feasible ω j
        _ = I.C j := by simp
    have hle : relaxedCost I μ lam π.z ≤ cost I μ π.z := by
      rw [wd_rel_eq]
      have : ∑ j, lam j * (∑ i ∈ I.Nset j, ∑ t : Fin T,
          (∫ ω, π.z t ω i j ∂demandMeasure μ) - I.C j) ≤ 0 :=
        Finset.sum_nonpos fun j _ =>
          mul_nonpos_of_nonneg_of_nonpos (hlam j) (sub_nonpos.2 (hS j))
      linarith
    exact (iInf_le (fun π' : RelaxedPolicy I μ => ((relaxedCost I μ lam π'.z : ℝ) : EReal))
      ⟨π.z, π.isPolicy, hint⟩).trans (EReal.coe_le_coe_iff.2 hle)
  have hne : Nonempty (FeasiblePolicy I T) :=
    ⟨⟨fun _ _ _ _ => 0, ⟨fun _ _ _ => measurable_const, fun _ _ _ _ => rfl,
      fun _ _ _ _ => le_refl _, fun _ _ _ _ _ => rfl⟩, fun ω j => by simpa using hI.1 j⟩⟩
  unfold Vstar
  induction h : Vlam I μ lam using EReal.rec with
  | bot => exact bot_le
  | top =>
    obtain ⟨π⟩ := hne
    have := hP π
    rw [h] at this
    exact absurd this (by simp)
  | coe v =>
    rw [h] at hP
    exact EReal.coe_le_coe_iff.2 (le_ciInf fun π => EReal.coe_le_coe_iff.1 (hP π))

theorem solution {M N T : ℕ} (I : Instance M N) (hI : I.Valid) (Dbar : ℝ)
    (hD : 0 < Dbar) (μ : Fin N → Fin T → Measure ℝ) [∀ i t, IsProbabilityMeasure (μ i t)]
    (hμ : ∀ i t, μ i t (Set.Icc 0 Dbar) = 1)
    (lam : Fin M → ℝ) (y : Fin N → Fin T → ℝ) (hy : ∀ i t, 0 ≤ y i t ∧ y i t ≤ Dbar)
    (ρ : Fin N → Fin M → ℝ) (hρ : IsAllocation I ρ)
    (hopt : ((relaxedCost I μ lam (bsShip y ρ) : ℝ) : EReal) = Vlam I μ lam)
    (hcs : CompSlack I μ lam y ρ) :
    ubCost I μ y ρ = relaxedCost I μ lam (bsShip y ρ) ∧
      relaxedCost I μ lam (bsShip y ρ) ≤ Vstar I μ := by
  refine ⟨?_, ?_⟩
  · rw [wd_rel_eq, ubCost]
    have hz : ∀ j, lam j * (∑ i ∈ I.Nset j, ∑ t : Fin T,
        (∫ ω, bsShip y ρ t ω i j ∂demandMeasure μ) - I.C j) = 0 := by
      intro j
      have h3 := (hcs j).2.2
      rw [Finset.sum_comm] at h3
      simpa only [bsShip, integral_const_mul] using h3
    simp [hz]
  · have hlam : 0 ≤ lam := fun j => (hcs j).1
    have h := wd_weak_duality I hI Dbar hD μ hμ lam hlam
    rw [← hopt] at h
    exact EReal.coe_le_coe_iff.1 h
