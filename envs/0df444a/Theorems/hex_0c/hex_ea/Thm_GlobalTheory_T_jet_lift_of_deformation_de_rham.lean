-- Prove2me | Theorems.hex_0c.hex_ea.Thm_GlobalTheory_T_jet_lift_of_deformation_de_rham
-- name    : GlobalTheory.T.jet_lift_of_deformation_de_rham
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:19:59.127708+00:00
-- url     : https://prove2.me/theorems/0ceaa2d3-a789-5b64-9065-cd5f9bcbb291
-- title:
--   T: jet lift of deformation de rham
-- statement:
--   The T construction uses the jet lift of deformation de rham property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetLiftOfDeformationDeRhamStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetLiftOfDeformationDeRhamStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetLiftOfDeformationDeRham
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_7d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetLiftOfDeformationDeRhamStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jet_lift_of_deformation_de_rham : GlobalTheory.Published.GrothendieckDeformation → GlobalTheory.Published.AbelianDeRham → GlobalTheory.Published.AbelianDualCrystal → JetLift := by sorry
