-- Prove2me | Theorems.hex_21.hex_54.Thm_GlobalTheory_TempClose_rankTwo
-- name    : GlobalTheory.TempClose.rankTwo
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:24:41.417054+00:00
-- url     : https://prove2.me/theorems/2154085d-51b7-5f41-a126-238a53b47517
-- title:
--   Temp Close: rank Two
-- statement:
--   The Temp Close construction uses the rank Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/Adm7OfAutomorphicCsdTemperedPurity.lean#L32-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/Adm7OfAutomorphicCsdTemperedPurity.lean#L32-L55

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_af.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__RegularAlgebraicPurity_b7c1bd28837ca047
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RankOneLocalComponentDet
import Definitions.hex_da.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharLocalComponentExistsUniqueUnitary
import Definitions.hex_49.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameterStatement
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRecLawsSuppUnitSurj
import Definitions.hex_5c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleOfRankOneUnitary
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_35.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Adm7OfAutomorphicCsdTemperedPurity
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_GalOfCusp_IsAttached_tempered
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TempClose
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL

theorem GlobalTheory.TempClose.rankTwo (hAF : GlobalTheory.Published.AutomorphicFormsFiniteGL) (hT : GlobalTheory.Published.CohomologicalCsdTempered)
    (hRP : GlobalTheory.Published.RegularAlgebraicPurity) (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D)
    (a : ℕ) (π : D.naut.CG a) (ha : 2 ≤ a) (hc : D.naut.csd π) (hr : D.naut.ralg π) (w : PlE D.host) :
    D.naut.tempered (D.naut.locG π w) := by sorry
