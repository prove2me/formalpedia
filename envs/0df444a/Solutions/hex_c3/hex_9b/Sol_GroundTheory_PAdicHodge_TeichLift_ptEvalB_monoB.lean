-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.ptEvalB_monoB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:16:59.153719+00:00
-- url     : https://prove2.me/submissions/68dc9f5f-2af3-4f7e-b0ad-b933ad1d330f

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Theorems.hex_a1.hex_49.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_monoB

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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ξ : T.int} (hξ : T.IsPrimOne ξ) (i : ℤ) (c : L) :
    ‖T.ptEvalB hξ (T.monoB i c)‖ = ‖c‖ * T.ptRad ξ ^ i := by
  rw [ptEvalB, coeffB_monoB, ptEvalSeq, tsum_eq_single i (fun n hn => by
    rw [ptTerm, Pi.single_apply, if_neg hn, map_zero, mul_zero]), norm_ptTerm, Pi.single_eq_same]
end GroundTheory.PAdicHodge.TeichLift
