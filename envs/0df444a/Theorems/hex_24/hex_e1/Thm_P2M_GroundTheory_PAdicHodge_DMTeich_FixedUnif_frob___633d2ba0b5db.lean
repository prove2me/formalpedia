-- Prove2me | Theorems.hex_24.hex_e1.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_frob___633d2ba0b5db
-- name    : P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_frob___633d2ba0b5db
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:30:54.339057+00:00
-- url     : https://prove2.me/theorems/24e10f2f-4e57-5655-87de-c91ac70917ae
-- title:
--   P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif frob   633d2ba0b5db: P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif frob   633d2ba0b5db
-- statement:
--   The P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif frob   633d2ba0b5db construction uses the P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif frob   633d2ba0b5db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L117-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L117-L117

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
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
open GroundTheory.PAdicHodge.DMTeich.FixedUnif
variable {F : T.TeichFrob} (U : FixedUnif F)

theorem P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_frob___633d2ba0b5db : F.toB U.ϖ = U.ϖ := by sorry

alias «GroundTheory».«PAdicHodge».«DMTeich».«FixedUnif».«frob_ϖ» := P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_frob___633d2ba0b5db
