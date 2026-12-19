-- Prove2me | Theorems.hex_23.hex_ef.Thm_UpperTheory_Gal_InertialTypesAlt_L_elemTest
-- name    : UpperTheory.Gal.InertialTypesAlt.L.elemTest
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T02:58:16.962102+00:00
-- url     : https://prove2.me/theorems/23efaeeb-9657-519d-b39e-c72fb2244789
-- title:
--   L: elem Test
-- statement:
--   The L construction uses the elem Test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/ElemTest.lean#L73-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/ElemTest.lean#L73-L115

import Mathlib
import Definitions.hex_33.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_MatchSmulAlt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_BallSub
import Definitions.hex_fe.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubiniHolds
import Definitions.hex_f5.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_ElemTest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain ValuativeRel Matrix GroundTheory.Global GroundTheory.Global.SemiLocal
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
open GlobalTheory.SmGL hiding iwahori
open PositivityTheory.Rg.Tf.Geo (incFin galFin)
open UpperTheory.V.Published UpperTheory.CBC
open scoped Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.InertialTypesAlt UpperTheory.Gal.InertialTypesAlt.L

theorem UpperTheory.Gal.InertialTypesAlt.L.elemTest : ElemTest := by sorry
