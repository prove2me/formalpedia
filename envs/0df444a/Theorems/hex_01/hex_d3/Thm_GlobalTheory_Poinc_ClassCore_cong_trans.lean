-- Prove2me | Theorems.hex_01.hex_d3.Thm_GlobalTheory_Poinc_ClassCore_cong_trans
-- name    : GlobalTheory.Poinc.ClassCore.cong_trans
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T03:40:58.835923+00:00
-- url     : https://prove2.me/theorems/01d3abd5-54eb-5426-8200-8b695c01f45a
-- title:
--   Class Core: cong trans
-- statement:
--   The Class Core construction uses the cong trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFourierClassSumsMemIntegralClosureGalois.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFourierClassSumsMemIntegralClosureGalois.lean#L32-L36

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupStalkNoetherianNormalFractionRing
import Definitions.hex_62.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHom
import Definitions.hex_59.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePoint
import Definitions.hex_a1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoPullComp
import Definitions.hex_50.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEquivOfSameCentre
import Definitions.hex_2c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagEndIsMonHom
import Definitions.hex_4b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongModOfMkEq
import Definitions.hex_8a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabOntoAndKer
import Definitions.hex_55.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLab
import Definitions.hex_0d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsLift
import Definitions.hex_c9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureStalkFibre
import Definitions.hex_9b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeEqOfNatCastEqZero
import Definitions.hex_81.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOOfPowEqOne
import Definitions.hex_e8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFourierClassSumsMemIntegralClosureGalois
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_SW_Lev_cong_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.ClassCore

theorem GlobalTheory.Poinc.ClassCore.cong_trans {X : Type} [AddCommGroup X] {m : ℕ} {x y z : X} (h : CongMod m x y) (h' : CongMod m y z) :
    CongMod m x z := by sorry
