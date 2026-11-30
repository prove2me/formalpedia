-- Prove2me | solution 1 for Formalism.L2.Th1.GD.norm_map_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:16:18.343928+00:00
-- url     : https://prove2.me/submissions/abcddcdd-1287-4b3b-94c6-3183780d0649

import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_4f.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Inertia
import Theorems.hex_30.hex_14.Thm_Formalism_L2_Th1_GD_norm_le_one_of_isIntegralElem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.Th1.GD
theorem _root_.solution {E : Type} [Field E] [NumberField E] (ψ : E →+* ℂ_[p]) (y : 𝓞 E) :
    ‖ψ (y : E)‖ ≤ 1 := by
  obtain ⟨P, hP, hPx⟩ := RingOfIntegers.isIntegral_coe y
  refine norm_le_one_of_isIntegralElem ⟨P, hP, ?_⟩
  have h := congrArg ψ hPx
  rw [Polynomial.hom_eval₂, map_zero] at h
  rw [← h]
  congr 1
  exact Subsingleton.elim _ _
end Formalism.L2.Th1.GD
