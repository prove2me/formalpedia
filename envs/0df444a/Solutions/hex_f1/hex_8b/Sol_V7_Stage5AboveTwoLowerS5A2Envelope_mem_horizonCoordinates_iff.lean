-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.mem_horizonCoordinates_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:04:30.411927+00:00
-- url     : https://prove2.me/submissions/dbdf723f-ca84-4c15-85b8-bb06ff20e272

import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Definitions.hex_d8.hex_70.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PhysicalLower

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {d T : ℕ} (hTd : T ≤ d) (j : Fin d) :
    j ∈ horizonCoordinates d T hTd ↔ j.val < T := by
  constructor
  · intro hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    exact i.isLt
  · intro hj
    let i : Fin T := ⟨j.val, hj⟩
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl
end V7.Stage5AboveTwoLowerS5A2Envelope
