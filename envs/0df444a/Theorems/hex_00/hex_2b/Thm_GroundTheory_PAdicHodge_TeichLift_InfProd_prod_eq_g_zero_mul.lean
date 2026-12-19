-- Prove2me | Theorems.hex_00.hex_2b.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_prod_eq_g_zero_mul
-- name    : GroundTheory.PAdicHodge.TeichLift.InfProd.prod_eq_g_zero_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:03:56.32856+00:00
-- url     : https://prove2.me/theorems/002b507a-1e35-5d8a-a931-9d5fe2ce11c9
-- title:
--   Inf Prod: prod eq g zero mul
-- statement:
--   The Inf Prod construction uses the prod eq g zero mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L189-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L189-L191

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open Filter Topology

theorem GroundTheory.PAdicHodge.TeichLift.InfProd.prod_eq_g_zero_mul {ρ0 : Set.Ioo (0 : ℝ) 1} (F : T.InfProd ρ0) :
    F.prod = F.g 0 * (F.shift 1).prod := by sorry
