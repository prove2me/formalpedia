-- Prove2me | Theorems.hex_1e.hex_e9.Thm_UpperTheory_Gal_InertialTypesAlt_L_elemPairJ
-- name    : UpperTheory.Gal.InertialTypesAlt.L.elemPairJ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T03:33:38.878909+00:00
-- url     : https://prove2.me/theorems/1ee96856-6048-5fa8-9ec6-1ec415a8cbe9
-- title:
--   L: elem Pair J
-- statement:
--   The L construction uses the elem Pair J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/ElemPairJ.lean#L112-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/ElemPairJ.lean#L112-L203

import Mathlib
import Definitions.hex_2d.hex_a7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_SmallRadAlt
import Definitions.hex_9f.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_BallLev
import Definitions.hex_fb.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_ConjEntry
import Definitions.hex_b3.hex_88.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_SmallRad
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_BallSub
import Definitions.hex_da.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_BrMain
import Definitions.hex_12.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_Places
import Definitions.hex_63.hex_23.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_ElemPairJ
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
open UpperTheory.ConvolutionTheory UpperTheory.Gal.Join
open UpperTheory.Gal.InertialTypesAlt.L

theorem UpperTheory.Gal.InertialTypesAlt.L.elemPairJ :
    UpperTheory.Gal.InertialTypesAlt.L.ElemPair → UpperTheory.Gal.Join.ElemPairJ := by sorry
