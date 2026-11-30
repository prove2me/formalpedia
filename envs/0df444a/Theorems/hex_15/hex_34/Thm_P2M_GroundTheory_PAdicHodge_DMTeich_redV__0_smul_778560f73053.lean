-- Prove2me | Theorems.hex_15.hex_34.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_redV__0_smul_778560f73053
-- name    : P2M_GroundTheory_PAdicHodge_DMTeich_redV__0_smul_778560f73053
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:37:40.353882+00:00
-- url     : https://prove2.me/theorems/15347fd6-66e6-4911-be8c-c24e42c831a4
-- title:
--   P2 M Ground Theory PAdic Hodge DMTeich red V  0 smul 778560f73053: P2 M Ground Theory PAdic Hodge DMTeich red V  0 smul 778560f73053
-- statement:
--   The P2 M Ground Theory PAdic Hodge DMTeich red V  0 smul 778560f73053 construction uses the P2 M Ground Theory PAdic Hodge DMTeich red V  0 smul 778560f73053 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L558-L560
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L558-L560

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

theorem P2M_GroundTheory_PAdicHodge_DMTeich_redV__0_smul_778560f73053 (x : ι → Γ) : redV T (U.ϖ0 • x) = 0 := by sorry

alias «GroundTheory».«PAdicHodge».«DMTeich».«redV_ϖ0_smul» := P2M_GroundTheory_PAdicHodge_DMTeich_redV__0_smul_778560f73053
