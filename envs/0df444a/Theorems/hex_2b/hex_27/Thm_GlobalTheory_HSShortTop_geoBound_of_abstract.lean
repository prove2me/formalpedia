-- Prove2me | Theorems.hex_2b.hex_27.Thm_GlobalTheory_HSShortTop_geoBound_of_abstract
-- name    : GlobalTheory.HSShortTop.geoBound_of_abstract
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:31:48.028572+00:00
-- url     : https://prove2.me/theorems/2b27679a-c5c6-5937-b538-9ac4594331a2
-- title:
--   HSShort Top: geo Bound of abstract
-- statement:
--   The HSShort Top construction uses the geo Bound of abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExplicitArithmeticHilbertSamuelBound.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExplicitArithmeticHilbertSamuelBound.lean#L23-L47

import Definitions.hex_c7.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InclEquiv
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_51.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormEqOfCsq
import Definitions.hex_34.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelFiltrationAtGoodSectionsStatement
import Definitions.hex_9b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelLatticeSystemHypStatement
import Definitions.hex_37.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSystemSlopeBoundOfDeterminantSlopeInequStatement
import Definitions.hex_b6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExplicitArithmeticHilbertSamuelBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSShortTop

theorem GlobalTheory.HSShortTop.geoBound_of_abstract : Quoted → BertiniNF → HeightTie → SlopeBound → GeoBound := by sorry
