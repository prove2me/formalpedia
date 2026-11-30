-- Prove2me | solution 1 for GlobalTheory.Cong.polyApprox_of_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:40.812258+00:00
-- url     : https://prove2.me/submissions/0c769bbf-a340-4771-9366-0fe3f06a9f1a

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormAevalSubLe
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Theorems.hex_f2.hex_22.Thm_GlobalTheory_Cong_aeval_sub_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cong
variable {k : Type} [NormedField k]
variable [NormOneClass k] [IsUltrametricDist k]
namespace GlobalTheory.Cong
theorem _root_.solution {J : Type} {θ : J → k} {S : Set (J → k)} (hθ : ∀ j, ‖θ j‖ ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ η ∈ S, (∀ j, ‖η j‖ ≤ 1) ∧ ∀ j, ‖θ j - η j‖ ≤ ε) : PolyApprox θ S := fun ε hε => by
  obtain ⟨η, hηS, hη1, hθη⟩ := h ε hε
  refine ⟨{η}, fun _ => 1, by simpa using hηS, fun P => ?_⟩
  simpa using (aeval_sub_le hε.le hθ hη1 hθη P).2.2
end GlobalTheory.Cong
