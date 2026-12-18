-- Prove2me | Theorems.hex_23.hex_45.Thm_GlobalTheory_CovTop_DefLow_covering_low_defect
-- name    : GlobalTheory.CovTop.DefLow.covering_low_defect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:45:56.164559+00:00
-- url     : https://prove2.me/theorems/23454f43-3c64-5d42-8f11-6b227ad7486c
-- title:
--   Def Low: covering low defect
-- statement:
--   The Def Low construction uses the covering low defect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/CoveringLowDefectBound.lean#L13-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/CoveringLowDefectBound.lean#L13-L42

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_d9.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDefinitionFromAnchor
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_64.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_DefectBoundOfConnected
import Definitions.hex_f2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDefinitionFromAnchorStatement
import Definitions.hex_56.hex_62.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_CoveringLowDefectBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.DefPt GlobalTheory.FlatLine
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.DefLow

theorem GlobalTheory.CovTop.DefLow.covering_low_defect : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → Gram → Anchor → LowDef := by sorry
