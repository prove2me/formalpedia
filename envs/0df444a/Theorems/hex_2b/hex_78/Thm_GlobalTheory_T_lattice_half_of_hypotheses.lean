-- Prove2me | Theorems.hex_2b.hex_78.Thm_GlobalTheory_T_lattice_half_of_hypotheses
-- name    : GlobalTheory.T.lattice_half_of_hypotheses
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:26:30.905159+00:00
-- url     : https://prove2.me/theorems/2b78af2f-4a9e-5cc9-bbe8-45accf6d2241
-- title:
--   T: lattice half of hypotheses
-- statement:
--   The T construction uses the lattice half of hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeHalfOfPrintedResultsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeHalfOfPrintedResultsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_20.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHalfOfPublished
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_df.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHalfOfPrintedResultsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts

theorem GlobalTheory.T.lattice_half_of_hypotheses : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.PrismaticDieudonnePerfd → GlobalTheory.GroupBplus.GroupAllSt → LatHalfSt := by sorry
