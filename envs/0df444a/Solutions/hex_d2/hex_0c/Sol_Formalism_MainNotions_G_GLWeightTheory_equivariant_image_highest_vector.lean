-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.equivariant_image_highest_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:07:24.110542+00:00
-- url     : https://prove2.me/submissions/0d1de15c-a096-45c2-824c-409a44168322

import Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Theorems.hex_95.hex_3d.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSp_iff_diagonal_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (E' : GLOps n K V') (T : V →ₗ[K] V') (hT : IsEquivariantMap E E' T)
    (mu : Fin n → ℤ) (v : V) (hv : IsHWV E mu v) (h0 : T v ≠ 0) : IsHWV E' mu (T v) :=  by
  obtain ⟨hv0, hvw, hvh⟩ := hv
  refine ⟨h0, ?_, fun a b hab => ?_⟩
  · rw [mem_weightSp_iff_diagonal_apply] at hvw ⊢
    intro a
    rw [← hT, hvw a, map_smul]
  · rw [← hT, hvh a b hab, map_zero]
end Formalism.MainNotions.G.GLWeightTheory
