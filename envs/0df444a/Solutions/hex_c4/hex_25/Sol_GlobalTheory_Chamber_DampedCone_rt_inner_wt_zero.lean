-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.rt_inner_wt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:44:02.036887+00:00
-- url     : https://prove2.me/submissions/83825671-067c-49a2-9dc1-5a51497cb066

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_6d.hex_12.Thm_GlobalTheory_Chamber_DampedCone_wt_mem
import Theorems.hex_91.hex_fa.Thm_GlobalTheory_Chamber_DampedCone_rt_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {P Q : Finset (SV k)} {u v : SV k} (hQ : Q ⊆ P.erase u) (hv : v ∈ P.erase u) :
    ⟪rt P u, wt Q v⟫_ℝ = 0 := rt_inner u (wt_mem hQ hv)
end GlobalTheory.Chamber.DampedCone
