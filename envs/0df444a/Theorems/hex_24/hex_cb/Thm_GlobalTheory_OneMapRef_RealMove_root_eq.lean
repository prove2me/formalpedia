-- Prove2me | Theorems.hex_24.hex_cb.Thm_GlobalTheory_OneMapRef_RealMove_root_eq
-- name    : GlobalTheory.OneMapRef.RealMove.root_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:07:00.168615+00:00
-- url     : https://prove2.me/theorems/24cb5ea7-aa6b-5388-aa40-a324d28286e9
-- title:
--   Real Move: root eq
-- statement:
--   The Real Move construction uses the root eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RealPointMovesAdelicThetaByDetCharacter.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RealPointMovesAdelicThetaByDetCharacter.lean#L29-L34

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctionsStatement
import Definitions.hex_86.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumRealPlacesFockVacuumCharacterStatement
import Definitions.hex_f4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdeleAt
import Definitions.hex_ee.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealCharacter
import Definitions.hex_89.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockConj
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulFunEqOneOfEqOneOnMaxCompact
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_fe.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealPointMovesAdelicThetaByDetCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.RealMove
open GlobalTheory.IndefiniteRowSideFullHecke.VacuumCharacterDeterminant (detPos detNeg vacChar)
open scoped ComplexOrder
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.OneMapRef.RealMove.root_eq {χ : (AE D)ˣ →* Circle} {n : ℕ} (h : ResEta D χ n) (hn : Even n) {g : GA D T} {x x' : (AE D)ˣ}
    (hx : IsDetRoot T g x) (hx' : IsDetRoot T g x') : χ x' = χ x := by sorry
