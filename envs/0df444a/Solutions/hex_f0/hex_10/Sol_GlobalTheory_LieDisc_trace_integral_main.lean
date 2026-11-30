-- Prove2me | solution 1 for GlobalTheory.LieDisc.trace_integral_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:44:30.521624+00:00
-- url     : https://prove2.me/submissions/114faa69-616a-4c6a-bbc1-eb31fc8fdbd9

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_f3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndLatticeTraceIntegral
import Theorems.hex_b1.hex_47.Thm_GlobalTheory_LieDisc_isIntegral_trace_of_mem_endLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc
open NumberField Matrix Polynomial GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
namespace GlobalTheory.LieDisc
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (Y : Matrix (Fin r) (Fin r) E),
    SelfDualLat G Λ → Y ∈ endLat Λ → IsIntegral ℤ Y.trace :=
  fun _ _ _ _ _ G Λ Y hS hY => isIntegral_trace_of_mem_endLat G Λ Y hS hY
end GlobalTheory.LieDisc
