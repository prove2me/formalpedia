-- Prove2me | solution 1 for GroundTheory.PAdicHodge.AnnulusRing.lowIndex_eq_highIndex_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:36:23.255258+00:00
-- url     : https://prove2.me/submissions/30c15df7-4f9b-46f8-9909-adf70de630d1

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Theorems.hex_f9.hex_ad.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_convergesAt
import Theorems.hex_54.hex_93.Thm_GroundTheory_PAdicHodge_Laurent_cmul_zero
import Theorems.hex_fc.hex_06.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_cmul
import Theorems.hex_a8.hex_45.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_le_lowIndex
import Theorems.hex_1e.hex_09.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_single_zero_one
import Theorems.hex_b3.hex_5e.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_cmul
import Theorems.hex_e4.hex_2e.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_le_highIndex
import Theorems.hex_51.hex_1e.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_single_zero_one
import Theorems.hex_6a.hex_9d.Thm_GroundTheory_PAdicHodge_Laurent_zero_cmul
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.AnnulusRing
variable {I : Set ℝ} [Fact (∃ ρ ∈ I, 0 < ρ)]
namespace GroundTheory.PAdicHodge.AnnulusRing
theorem _root_.solution {α β : ℝ} [Fact (∃ ρ ∈ Set.Icc α β, 0 < ρ)]
    (hα : 0 < α) {f : AnnulusRing K (Set.Icc α β)} (hf : IsUnit f) :
    lowIndex f.coeff α = highIndex f.coeff β := by
  obtain ⟨u, rfl⟩ := hf
  set g := ((u⁻¹ : (AnnulusRing K (Set.Icc α β))ˣ) : AnnulusRing K (Set.Icc α β))
  have hfg : cmul (u : AnnulusRing K (Set.Icc α β)).coeff g.coeff = Pi.single 0 1 :=
    congrArg AnnulusRing.coeff u.mul_inv
  obtain ⟨ρ₀, hρ₀, -⟩ := (Fact.out : ∃ ρ ∈ Set.Icc α β, 0 < ρ)
  have hαβ : α ≤ β := hρ₀.1.trans hρ₀.2
  have hne : (Pi.single 0 (1 : K) : ℤ → K) ≠ 0 := fun h0 => by simpa using congrFun h0 0
  have hf0 : (u : AnnulusRing K (Set.Icc α β)).coeff ≠ 0 := fun h0 => hne (by rw [← hfg, h0, zero_cmul])
  have hg0 : g.coeff ≠ 0 := fun h0 => hne (by rw [← hfg, h0, cmul_zero])
  have key : ∀ ρ ∈ Set.Icc α β, lowIndex (u : AnnulusRing K (Set.Icc α β)).coeff ρ =
      highIndex (u : AnnulusRing K (Set.Icc α β)).coeff ρ ∧
      lowIndex g.coeff ρ = -lowIndex (u : AnnulusRing K (Set.Icc α β)).coeff ρ ∧
      highIndex g.coeff ρ = -lowIndex (u : AnnulusRing K (Set.Icc α β)).coeff ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hα.trans_le hρ.1
    have cf := (u : AnnulusRing K (Set.Icc α β)).convergesAt hρ hρ0
    have cg := g.convergesAt hρ hρ0
    have e1 := lowIndex_cmul hρ0 cf cg hf0 hg0
    have e2 := highIndex_cmul hρ0 cf cg hf0 hg0
    rw [hfg, lowIndex_single_zero_one hρ0] at e1
    rw [hfg, highIndex_single_zero_one hρ0] at e2
    have l1 := lowIndex_le_highIndex hρ0 cf hf0
    have l2 := lowIndex_le_highIndex hρ0 cg hg0
    refine ⟨by omega, by omega, by omega⟩
  rcases hαβ.lt_or_eq with hlt | heq
  · have a1 := highIndex_le_lowIndex hα hlt
      ((u : AnnulusRing K (Set.Icc α β)).convergesAt ⟨le_rfl, hαβ⟩ hα)
      ((u : AnnulusRing K (Set.Icc α β)).convergesAt ⟨hαβ, le_rfl⟩ (hα.trans hlt)) hf0
    have a2 := highIndex_le_lowIndex hα hlt (g.convergesAt ⟨le_rfl, hαβ⟩ hα)
      (g.convergesAt ⟨hαβ, le_rfl⟩ (hα.trans hlt)) hg0
    obtain ⟨k1, k2, k3⟩ := key α ⟨le_rfl, hαβ⟩
    obtain ⟨k1', k2', k3'⟩ := key β ⟨hαβ, le_rfl⟩
    omega
  · subst heq
    exact (key α ⟨le_rfl, le_rfl⟩).1
end GroundTheory.PAdicHodge.AnnulusRing
