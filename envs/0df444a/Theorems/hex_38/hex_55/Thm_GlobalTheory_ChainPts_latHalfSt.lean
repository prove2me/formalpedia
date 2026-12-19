-- Prove2me | Theorems.hex_38.hex_55.Thm_GlobalTheory_ChainPts_latHalfSt
-- name    : GlobalTheory.ChainPts.latHalfSt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:57:02.303806+00:00
-- url     : https://prove2.me/theorems/38559e4c-0e32-5f1a-8812-074b7f2f2e1b
-- title:
--   Chain Pts: lat Half St
-- statement:
--   The Chain Pts construction uses the lat Half St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeHalfOfPublished.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeHalfOfPublished.lean#L17-L19

import Mathlib
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransport
import Definitions.hex_7d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCoveringStatement
import Definitions.hex_9d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainCoverOfPrintedResultsStatement
import Definitions.hex_20.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHalfOfPublished
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.ChainPts

theorem GlobalTheory.ChainPts.latHalfSt (h₁ : GlobalTheory.CovTop.Hypotheses2) (h₂ : GlobalTheory.CovHt.HypothesesH) (h₃ : GlobalTheory.Published.PrismaticDieudonnePerfd)
    (h₄ : GlobalTheory.GroupBplus.GroupAllSt) : LatHalfSt := by sorry
