-- Prove2me | solution 1 for GlobalTheory.T.coordsSecondKind_formPreservingGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:39:33.107101+00:00
-- url     : https://prove2.me/submissions/59942ae3-9b0f-4a0a-9611-b2db096d8ba1

import Mathlib
import Definitions.hex_39.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsSecondKindFormPreservingGroup
import Mathlib
import Definitions.hex_7a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsSecondKindFormPreservingGroupStatement
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_5b.Thm_GlobalTheory_ClosedMatGroup_coords_second_kind_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ), ∃ (d : ℕ) (Z : Fin d → Matrix (Fin m) (Fin m) ℂ) (s : Matrix (Fin m) (Fin m) ℂ → Fin d → ℝ), (∀ i, (Z i)ᴴ * A + A * Z i = 0) ∧ Tendsto s (𝓝[{X : Matrix (Fin m) (Fin m) ℂ | Xᴴ * A * X = A}] 1) (𝓝 0) ∧ ∀ᶠ X in 𝓝[{X : Matrix (Fin m) (Fin m) ℂ | Xᴴ * A * X = A}] 1, X = (List.ofFn fun i => NormedSpace.exp (s X i • Z i)).prod := by
  first | exact @GlobalTheory.ClosedMatGroup.coords_second_kind_unitary | exact GlobalTheory.ClosedMatGroup.coords_second_kind_unitary | (intros; apply GlobalTheory.ClosedMatGroup.coords_second_kind_unitary <;> assumption)
end _root_.GlobalTheory.T
