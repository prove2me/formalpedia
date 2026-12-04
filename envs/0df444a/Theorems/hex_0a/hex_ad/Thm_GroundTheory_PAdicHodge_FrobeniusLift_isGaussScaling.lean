-- Prove2me | Theorems.hex_0a.hex_ad.Thm_GroundTheory_PAdicHodge_FrobeniusLift_isGaussScaling
-- name    : GroundTheory.PAdicHodge.FrobeniusLift.isGaussScaling
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:46:16.52252+00:00
-- url     : https://prove2.me/theorems/0aadf0d3-4a7f-59d0-a766-9e3260fa8ac7
-- title:
--   Frobenius Lift: is Gauss Scaling
-- statement:
--   The Frobenius Lift construction uses the is Gauss Scaling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L268-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L268-L269

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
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
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]

theorem GroundTheory.PAdicHodge.FrobeniusLift.isGaussScaling (F : FrobeniusLift K) : Robba.IsGaussScaling F.phi F.q := by sorry
