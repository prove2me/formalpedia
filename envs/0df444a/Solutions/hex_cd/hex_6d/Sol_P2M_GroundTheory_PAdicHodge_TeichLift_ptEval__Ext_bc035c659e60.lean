-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_bc035c659e60
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:46:43.990803+00:00
-- url     : https://prove2.me/submissions/daacc2ba-f114-4f6f-87cc-7aae29c2a1c9

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Theorems.hex_17.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_coe
import Theorems.hex_93.hex_2e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptE___pow_dac862aae13e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (P : T.Pt) (hr : T.ptRad P.1 ≤ ρ0) :
    T.ptEval P.2 hr (T.πExt ρ0) = T.ptPi P.2 := by
  rw [πExt, ptEval_coe]
  show T.ptEvalB P.2 (algebraMap Γ T.B T.π) = _
  rw [ptEvalB_algebraMap, ← pow_one T.π, T.ptE_π_pow P.2 1, pow_one]
end GroundTheory.PAdicHodge.TeichLift
