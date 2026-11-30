-- Prove2me | Theorems.hex_47.hex_f4.Thm_GroundTheory_PAdicHodge_ACris_theta_algebraMap
-- name    : GroundTheory.PAdicHodge.ACris.theta_algebraMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T10:03:23.433381+00:00
-- url     : https://prove2.me/theorems/47f4e911-c2be-4073-b11b-f53877002667
-- title:
--   ACris: theta algebra Map
-- statement:
--   The ACris construction uses the theta algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FactorizationFactorialLe.lean#L255-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FactorizationFactorialLe.lean#L255-L257

import Mathlib
import Definitions.hex_63.hex_d7.Def_GroundTheory_PAdicHodge_AInfXi
import Definitions.hex_9a.hex_c1.Def_GroundTheory_PAdicHodge_ThetaPlus
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪" => normInteger K
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)

theorem GroundTheory.PAdicHodge.ACris.theta_algebraMap (x : AInf K p) :
    theta K p (algebraMap (AInf K p) (ACris K p) x) = θ x := by sorry
