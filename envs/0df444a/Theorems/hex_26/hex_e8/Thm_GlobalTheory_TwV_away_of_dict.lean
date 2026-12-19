-- Prove2me | Theorems.hex_26.hex_e8.Thm_GlobalTheory_TwV_away_of_dict
-- name    : GlobalTheory.TwV.away_of_dict
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:36:50.144584+00:00
-- url     : https://prove2.me/theorems/26e8469d-cebd-58f0-9099-82483241d11f
-- title:
--   Tw V: away of dict
-- statement:
--   The Tw V construction uses the away of dict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteSeriesIndependentAwayFromPlaceOverP.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteSeriesIndependentAwayFromPlaceOverP.lean#L13-L16

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteLatticeTuplePairsAdmissibleStatement
import Definitions.hex_ee.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SitePlaceInducesPositionEmbeddingsStatement
import Definitions.hex_cf.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteAwayOfPositivePairStatement
import Definitions.hex_c0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteSeriesIndependentAwayFromPlaceOverP
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
open GlobalTheory GlobalTheory.TwV

theorem GlobalTheory.TwV.away_of_dict : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S =>
    J.Dict std → S.Away) := by sorry
