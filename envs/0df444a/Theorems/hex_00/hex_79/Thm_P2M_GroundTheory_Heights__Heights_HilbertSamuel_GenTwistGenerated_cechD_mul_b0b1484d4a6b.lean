-- Prove2me | Theorems.hex_00.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cechD_mul_b0b1484d4a6b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cechD_mul_b0b1484d4a6b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:21:11.291967+00:00
-- url     : https://prove2.me/theorems/007967bd-59dc-545d-8ce6-00ce610033a8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated cech D mul b0b1484d4a6b: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated cech D mul b0b1484d4a6b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated cech D mul b0b1484d4a6b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated cech D mul b0b1484d4a6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L220-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L220-L227

import Mathlib
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cechD_mul_b0b1484d4a6b {z z' : KH.CechC S ι (MRingOver S ι ⧸ V) 0}
    (hz : KH.cechD S ι _ 0 z = 0) (hz' : KH.cechD S ι _ 0 z' = 0) :
    KH.cechD S ι (MRingOver S ι ⧸ V) 0 (fun J => z J * z' J) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenTwistGenerated».«cechD_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cechD_mul_b0b1484d4a6b
