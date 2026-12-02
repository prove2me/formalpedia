-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_DMTeich_frob_pow__0_93499d824e96
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T22:53:30.442658+00:00
-- url     : https://prove2.me/submissions/6b63a38e-ad02-44bf-b6ce-c0dd9e99d1c0

import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
variable {H : Type*} [AddCommGroup H] [Module T.B H]
theorem _root_.solution (e : ℕ) : ((F.φ : Γ →+* Γ) ^ e) U.ϖ0 = U.ϖ0  := by
  have hfix : (F.φ : Γ →+* Γ) U.ϖ0 = U.ϖ0 := U.φ_fix
  induction e with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    show ((F.φ : Γ →+* Γ) ^ n) ((F.φ : Γ →+* Γ) U.ϖ0) = U.ϖ0
    rw [hfix, ih]



