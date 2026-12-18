-- Prove2me | solution 1 for GlobalTheory.ConsNumber.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:43:10.309312+00:00
-- url     : https://prove2.me/submissions/6d0cad55-162f-48b0-a532-2e2c4be3c32c

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleModelCommutesStatement
import Definitions.hex_76.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousCollapseQ
import Definitions.hex_fc.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteLengthOfIsTorsion
import Definitions.hex_be.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernEvaluationCollapseVerticalStatement
import Definitions.hex_07.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousPolynomialDegreePinned
import Definitions.hex_e1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConsStatementOfPrismatic
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_ConsNumber_consSt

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.ConsNumber
namespace GlobalTheory.ConsNumber
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → ConsSt := consSt
end GlobalTheory.ConsNumber
