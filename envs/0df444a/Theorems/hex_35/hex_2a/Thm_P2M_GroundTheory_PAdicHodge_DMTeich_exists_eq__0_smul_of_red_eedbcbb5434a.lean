-- Prove2me | Theorems.hex_35.hex_2a.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_exists_eq__0_smul_of_red_eedbcbb5434a
-- name    : P2M_GroundTheory_PAdicHodge_DMTeich_exists_eq__0_smul_of_red_eedbcbb5434a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:15:31.717788+00:00
-- url     : https://prove2.me/theorems/352a7d4c-1ff1-5cc3-968b-7282d7629719
-- title:
--   P2 M Ground Theory PAdic Hodge DMTeich exists eq  0 smul of red eedbcbb5434a: P2 M Ground Theory PAdic Hodge DMTeich exists eq  0 smul of red eedbcbb5434a
-- statement:
--   The P2 M Ground Theory PAdic Hodge DMTeich exists eq  0 smul of red eedbcbb5434a construction uses the P2 M Ground Theory PAdic Hodge DMTeich exists eq  0 smul of red eedbcbb5434a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L564-L567
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L564-L567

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
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
variable {ι : Type*}
variable [Fintype ι]
variable {e : ℕ}
omit [Fintype ι]
variable (U)

theorem P2M_GroundTheory_PAdicHodge_DMTeich_exists_eq__0_smul_of_red_eedbcbb5434a (x : ι → Γ) (h : redV T x = 0) : ∃ y, x = U.ϖ0 • y := by sorry

alias «GroundTheory».«PAdicHodge».«DMTeich».«exists_eq_ϖ0_smul_of_red» := P2M_GroundTheory_PAdicHodge_DMTeich_exists_eq__0_smul_of_red_eedbcbb5434a
