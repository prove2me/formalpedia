-- Prove2me | solution 1 for GlobalTheory.ParahoricLowerBlock.lower_block_tame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:08.482924+00:00
-- url     : https://prove2.me/submissions/50a751a2-6e05-4fd3-a663-3a8790a1a86e

import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_03.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwoBlockParahoricLowerBlockDetTameCharacter
import Theorems.hex_97.hex_41.Thm_GlobalTheory_ParahoricLowerBlock_residue_eq_zero_iff_val
import Theorems.hex_bd.hex_0f.Thm_GlobalTheory_ParahoricLowerBlock_lower_block_det
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling
  GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
open GlobalTheory GlobalTheory.ParahoricLowerBlock
namespace GlobalTheory.ParahoricLowerBlock
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (ξ : kˣ →* ℂˣ), IsTame ξ →
  ∀ j ∈ parahoric k A D, (j : Matrix (A ⊕ D) (A ⊕ D) k).toBlocks₂₂.det ≠ 0 ∧
    ∀ d d' : kˣ, (d : k) = (j : Matrix (A ⊕ D) (A ⊕ D) k).toBlocks₂₂.det →
      (d' : k) = ((j⁻¹ : GL (A ⊕ D) k) : Matrix (A ⊕ D) (A ⊕ D) k).toBlocks₂₂.det → (ξ d : ℂ) * ξ d' = 1 := by
  intro k _ _ _ _ A D _ _ _ _ ξ hξ j hj
  obtain ⟨a, b, ha, hb, hab⟩ := lower_block_det A D j hj
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul, map_zero] at hab
    exact zero_ne_one hab
  refine ⟨?_, fun d d' hd hd' => ?_⟩
  · rw [ha]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective 𝒪[k] k)).2 ha0
  · have hv : valuation k (((d * d' : kˣ) : k) - 1) < 1 := by
      have e : ((d * d' : kˣ) : k) - 1 = algebraMap 𝒪[k] k (a * b - 1) := by
        rw [Units.val_mul, hd, hd', ha, hb, map_sub, map_mul, map_one]
      rw [e, ← residue_eq_zero_iff_val, map_sub, hab, map_one, sub_self]
    have := hξ (d * d') hv
    rw [map_mul] at this
    have := congrArg Units.val this
    simpa using this
end GlobalTheory.ParahoricLowerBlock
