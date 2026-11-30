-- Prove2me | Theorems.hex_03.hex_59.Thm_GroundTheory_PAdicHodge_DMTeich_sMod_iff
-- name    : GroundTheory.PAdicHodge.DMTeich.sMod_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:17:13.340262+00:00
-- url     : https://prove2.me/theorems/0359fc45-92cb-46e0-b857-a26c9c44af24
-- title:
--   DMTeich: s Mod iff
-- statement:
--   The DMTeich construction uses the s Mod iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L133-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L133-L136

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

theorem GroundTheory.PAdicHodge.DMTeich.sMod_iff (x y : Γ) (n : ℕ) :
    x ≡ y [SMOD ((Ideal.span {T.π}) ^ n • ⊤ : Submodule Γ Γ)] ↔
      x - y ∈ Ideal.span {U.ϖ0 ^ n} := by sorry
