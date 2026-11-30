-- Prove2me | Theorems.hex_22.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeff_prim_le
-- name    : GroundTheory.PAdicHodge.TeichLift.norm_coeff_prim_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:23:07.488093+00:00
-- url     : https://prove2.me/theorems/22408818-735c-5339-8ad4-cdbd304d4b59
-- title:
--   Teich Lift: norm coeff prim le
-- statement:
--   The Teich Lift construction uses the norm coeff prim le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsIsRootForallNormPowMulLe.lean#L132-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsIsRootForallNormPowMulLe.lean#L132-L133

import Mathlib
import Definitions.hex_d7.hex_e6.Def_GroundTheory_PAdicHodge_ExtRobbaRootPoly
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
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
open Polynomial
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
include hξ

theorem GroundTheory.PAdicHodge.TeichLift.norm_coeff_prim_le (n : ℕ) : ‖T.coeff (ξ : Γ) n‖ ≤ 1 := by sorry
