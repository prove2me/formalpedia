-- Prove2me | solution 1 for GroundTheory.PAdicHodge.AnnulusRing.isUnit_of_lowIndex_eq_highIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:52:56.118924+00:00
-- url     : https://prove2.me/submissions/1f8dc78d-e2b1-4d0b-b265-bc799e85b7c4

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Theorems.hex_f9.hex_ad.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_convergesAt
import Theorems.hex_51.hex_24.Thm_GroundTheory_PAdicHodge_Laurent_invDom_spec
import Theorems.hex_bb.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_weight_lt_of_lowIndex_eq_highIndex
import Theorems.hex_e4.hex_2e.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_le_highIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution {α β : ℝ} [Fact (∃ ρ ∈ Set.Icc α β, 0 < ρ)] (hα : 0 < α)
    (f : AnnulusRing K (Set.Icc α β)) (hf : f ≠ 0)
    (h : lowIndex f.coeff α = highIndex f.coeff β) : IsUnit f := by
  have hf0 : f.coeff ≠ 0 := fun e => hf (AnnulusRing.ext e)
  obtain ⟨ρ₀, hρ₀, -⟩ := (Fact.out : ∃ ρ ∈ Set.Icc α β, 0 < ρ)
  have hαβ : α ≤ β := hρ₀.1.trans hρ₀.2
  have hcα := f.convergesAt ⟨le_rfl, hαβ⟩ hα
  have hcβ := f.convergesAt ⟨hαβ, le_rfl⟩ (hα.trans_le hαβ)
  set N := lowIndex f.coeff α
  have key : ∀ ρ ∈ Set.Icc α β, lowIndex f.coeff ρ = N ∧ highIndex f.coeff ρ = N := by
    intro ρ hρ
    have hc := f.convergesAt hρ (hα.trans_le hρ.1)
    have h1 := lowIndex_mono hα hρ.1 hcα hc hf0
    have h2 := highIndex_mono (hα.trans_le hρ.1) hρ.2 hc hcβ hf0
    have h3 := lowIndex_le_highIndex (hα.trans_le hρ.1) hc hf0
    omega
  have hinv : ∀ ρ ∈ Set.Icc α β, ConvergesAt (invDom f.coeff N) ρ ∧
      cmul f.coeff (invDom f.coeff N) = Pi.single 0 1 := by
    intro ρ hρ
    have hρ0 := hα.trans_le hρ.1
    have hc := f.convergesAt hρ hρ0
    obtain ⟨k1, k2⟩ := key ρ hρ
    have := weight_lt_of_lowIndex_eq_highIndex hρ0 hc hf0 (k1.trans k2.symm)
    rw [k1] at this
    exact invDom_spec hρ0 hc hf0 this
  let g : AnnulusRing K (Set.Icc α β) :=
    ⟨invDom f.coeff N, fun ρ hρ _ => (hinv ρ hρ).1⟩
  have hfg : f * g = 1 := AnnulusRing.ext (hinv α ⟨le_rfl, hαβ⟩).2
  exact ⟨⟨f, g, hfg, by rw [mul_comm]; exact hfg⟩, rfl⟩
end GroundTheory.PAdicHodge.AnnulusRing
