-- Prove2me | Theorems.hex_04.hex_b7.Thm_GlobalTheory_Ex_Recognition_urec_of_abelian
-- name    : GlobalTheory.Ex.Recognition.urec_of_abelian
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:06:18.478126+00:00
-- url     : https://prove2.me/theorems/04b7aa53-b6c0-5ed2-9546-95e41e59f238
-- title:
--   Recognition: urec of abelian
-- statement:
--   The Recognition construction uses the urec of abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationRecognitionOfAbelianPartsIsoLabels.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationRecognitionOfAbelianPartsIsoLabels.lean#L17-L24

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaRecognitionMatchedPartsDimEqStatement
import Definitions.hex_06.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaRecognitionLatticeIsoAndTermsAgreeStatement
import Definitions.hex_8e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoOnGStatement
import Definitions.hex_81.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaRecognitionLabelsAgreeOfIsoStatement
import Definitions.hex_11.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationRecognitionOfAbelianPartsIsoLabels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Recognition

theorem GlobalTheory.Ex.Recognition.urec_of_abelian : UrCSt → URecSt := by sorry
