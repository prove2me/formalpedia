-- Prove2me | Theorems.hex_35.hex_fd.Thm_GlobalTheory_SquareZeroLift_isUnit_toAway
-- name    : GlobalTheory.SquareZeroLift.isUnit_toAway
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:03:34.996697+00:00
-- url     : https://prove2.me/theorems/35fdb830-940f-4632-99a9-31ff4350b524
-- title:
--   Square Zero Lift: is Unit to Away
-- statement:
--   The Square Zero Lift construction uses the is Unit to Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean#L162-L164

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.SquareZeroLift
variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]

theorem GlobalTheory.SquareZeroLift.isUnit_toAway (g : R) : IsUnit (algebraMap R (Localization.Away (algebraMap R S g)) g) := by sorry
