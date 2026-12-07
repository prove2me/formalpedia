-- Prove2me | solution 2 for GlobalTheory.LKCx.continuous_gAf_snd_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:55:57.31862+00:00
-- url     : https://prove2.me/submissions/10386305-9b9b-4d41-b17b-3173cc0f7a5a

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_67.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalCharacterIdealPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]
theorem solution (G : HTGroup p) :
    Continuous (fun g : G.GAf => ((((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).2)⁻¹ : (AfP p)ˣ) : AfP p)) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
