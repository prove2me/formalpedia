-- Prove2me | Theorems.hex_26.hex_a7.Thm_GlobalTheory_RowEx_Jet_jets_congr
-- name    : GlobalTheory.RowEx.Jet.jets_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:49:29.43009+00:00
-- url     : https://prove2.me/theorems/26a7e951-ce6b-5ea7-8dc2-daf724b9fa0b
-- title:
--   Jet: jets congr
-- statement:
--   The Jet construction uses the jets congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TrJetOfTrFlip.lean#L318-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TrJetOfTrFlip.lean#L318-L335

import Mathlib
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_14.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TrJetOfTrFlip
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open GlobalTheory.Mem GlobalTheory.Mem.Top
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.SignedHC Formalism.L2.Ker Matrix MvPolynomial
open GlobalTheory GlobalTheory.RowEx GlobalTheory.RowEx.Jet
variable {X X' : Stages}

theorem GlobalTheory.RowEx.Jet.jets_congr (hp : X'.B.toPre = X.B.toPre) {E : Env X.toD7} {E' : Env X'.toD7} {a : E.KT} {a' : E'.KT} {b : E.KR} {b' : E'.KR}
    (h1 : HEq E'.P E.P) (h2 : HEq E'.ov E.ov) (h3 : HEq E'.Vt E.Vt) (h4 : HEq E'.Vr E.Vr) (h5 : HEq E'.Λt E.Λt)
    (h6 : HEq E'.Λr E.Λr) (h7 : HEq E'.βt E.βt) (h8 : HEq E'.βr E.βr) (h9 : HEq E'.dat E.dat) (h10 : HEq E'.pr E.pr)
    (h11 : HEq E'.J E.J) (h12 : HEq E'.modulus E.modulus) (h13 : HEq E'.emb E.emb)
    (ha : ∀ j, j < X'.toD7.R.m → ∀ r r' x x' y y', HEq r' r → HEq x' x → HEq y' y → a j r x y → a' j r' x' y')
    (hb : ∀ j, j < X'.toD7.R.m → ∀ r r' x x' y y', HEq r' r → HEq x' x → HEq y' y → b j r x y → b' j r' x' y')
    (H : E.Jets a b) : E'.Jets a' b' := by sorry
