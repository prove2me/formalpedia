-- Prove2me | solution 1 for GlobalTheory.TorsionGerm.d10_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:29:35.31084+00:00
-- url     : https://prove2.me/submissions/a2a7635b-2338-4ffe-9f88-4d67a741605a

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_9c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionGerm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
  {τ τ' : E → Matrix (Fin g) (Fin g) ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [SMul ℂ W]
namespace GlobalTheory.TorsionGerm
theorem _root_.solution {f f' : V → W} {P : V} (hf : f =ᶠ[𝓝 P] f') (v : V) :
    d10 f P v = d10 f' P v := by
  unfold d10; rw [hf.fderiv_eq]
end GlobalTheory.TorsionGerm
