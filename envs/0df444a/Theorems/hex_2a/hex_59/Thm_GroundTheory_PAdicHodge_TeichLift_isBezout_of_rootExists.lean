-- Prove2me | Theorems.hex_2a.hex_59.Thm_GroundTheory_PAdicHodge_TeichLift_isBezout_of_rootExists
-- name    : GroundTheory.PAdicHodge.TeichLift.isBezout_of_rootExists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T06:49:24.311744+00:00
-- url     : https://prove2.me/theorems/2a59760c-48b5-57f0-b644-8409c047aea7
-- title:
--   Teich Lift: is Bezout of root Exists
-- statement:
--   The Teich Lift construction uses the is Bezout of root Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L273-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L273-L302

import Mathlib
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone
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
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE

theorem GroundTheory.PAdicHodge.TeichLift.isBezout_of_rootExists : IsBezout T.RobbaTilde := by sorry
