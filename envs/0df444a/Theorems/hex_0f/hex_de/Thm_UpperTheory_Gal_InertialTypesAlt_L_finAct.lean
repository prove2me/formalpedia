-- Prove2me | Theorems.hex_0f.hex_de.Thm_UpperTheory_Gal_InertialTypesAlt_L_finAct
-- name    : UpperTheory.Gal.InertialTypesAlt.L.finAct
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T03:24:08.969241+00:00
-- url     : https://prove2.me/theorems/0fde37d9-319a-5c13-b843-c9e33f1ffe49
-- title:
--   L: fin Act
-- statement:
--   The L construction uses the fin Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/FinAct.lean#L211-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/FinAct.lean#L211-L216

import Mathlib
import Definitions.hex_56.hex_6f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_FrobFactsAlt
import Definitions.hex_63.hex_03.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_InflFacts
import Definitions.hex_df.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_FinAct
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain ValuativeRel Matrix GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Geo (incFin galFin)
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.DZA UpperTheory.V.Published UpperTheory.CBC
open scoped Classical
open UpperTheory.Gal.InertialTypesAlt.L.FiniteActions

theorem UpperTheory.Gal.InertialTypesAlt.L.finAct :
    UpperTheory.Gal.InertialTypesAlt.L.FinAct := by sorry
