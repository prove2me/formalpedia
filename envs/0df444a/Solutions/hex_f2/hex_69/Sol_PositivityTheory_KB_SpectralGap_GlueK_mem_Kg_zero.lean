-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.GlueK.mem_Kg_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:25:33.296728+00:00
-- url     : https://prove2.me/submissions/55477f85-1ffc-4a29-a625-1f9d198c4bc8

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_62.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueK
import Theorems.hex_ac.hex_64.Thm_P2M_PositivityTheory_KB_SpectralGap_GlueK_dg_zero__c8421c098c59

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.GlueK
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
namespace PositivityTheory.KB.SpectralGap.GlueK
theorem _root_.solution (π : 𝓞 L) (g : Matrix.SpecialLinearGroup (Fin N) L) :
    g ∈ Kg L N π 0 ↔ ∃ a, iO L N a = g := by
  show (∃ γ, dg L N π 0 * mt L N g = mo L N γ * dg L N π 0) ↔ _
  rw [dg_zero']
  constructor
  · rintro ⟨γ, h⟩
    refine ⟨γ, Subtype.ext ?_⟩
    rw [one_mul, mul_one] at h
    exact h.symm
  · rintro ⟨a, rfl⟩
    exact ⟨a, by rw [one_mul, mul_one]; rfl⟩
end PositivityTheory.KB.SpectralGap.GlueK
