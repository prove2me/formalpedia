-- Prove2me | solution 1 for GroundTheory.LocalField.mul_mem_spanA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T07:58:12.006449+00:00
-- url     : https://prove2.me/submissions/7c3220d8-13fd-409e-a433-b40b717dca18

import Mathlib
import Definitions.hex_ba.hex_00.Def_GroundTheory_LocalFields_BrauerInductionIntegral
import Definitions.hex_a4.hex_8c.Def_GroundTheory_LocalFields_BrauerInductionElementary
import Definitions.hex_30.hex_f3.Def_GroundTheory_LocalFields_BrauerInductionSpan
import Theorems.hex_cc.hex_89.Thm_GroundTheory_LocalField_smul_mem_spanA_of_mem
import Theorems.hex_b7.hex_76.Thm_GroundTheory_LocalField_mul_mem_spanA_of_mem_spanZ
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Module Representation
open scoped Classical
variable {G : Type*} [Group G] [Fintype G]
variable {E : Subgroup G → Prop} (hE : ∀ K L : Subgroup G, E K → L ≤ K → E L)
  (hmono : ∀ K : Subgroup G, E K → ∀ χ : K → ℂ, IsIrrCharacter χ →
    ∃ (L : Subgroup K) (μ : L →* ℂˣ), χ = indLin L μ)
include hE hmono
namespace GroundTheory.LocalField
theorem _root_.solution {ζ : ℂ} {f g : G → ℂ} (hf : f ∈ spanA E ζ) (hg : g ∈ spanA E ζ) :
    f * g ∈ spanA E ζ := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, g', hg', rfl⟩ := hx
    rw [mul_smul_comm]
    exact smul_mem_spanA_of_mem ha (mul_mem_spanA_of_mem_spanZ hE hmono hf hg')
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul n x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ n hx
end GroundTheory.LocalField
