-- Prove2me | Theorems.hex_3b.hex_a0.Thm_GlobalTheory_UPoinc_ClassCore_cm_trans
-- name    : GlobalTheory.UPoinc.ClassCore.cm_trans
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T04:07:32.840593+00:00
-- url     : https://prove2.me/theorems/3ba0ccec-8e6b-5e2a-8b5e-03f956dbf7a2
-- title:
--   Class Core: cm trans
-- statement:
--   The Class Core construction uses the cm trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryClassSumsDeeperLevelIntegralClosure.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryClassSumsDeeperLevelIntegralClosure.lean#L19-L21

import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_aa.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassSumsDeeperLevelGeometricCoreStatement
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_31.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassSumsDeeperLevelIntegralClosure
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_81.hex_10.Thm_GlobalTheory_Poinc_GalTrans_cm_trans
import Theorems.hex_1d.hex_bd.Thm_GlobalTheory_UPoinc_ULabUniq_cm_trans
import Theorems.hex_34.hex_41.Thm_GlobalTheory_UPoinc_USum_cm_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.ClassCore

theorem GlobalTheory.UPoinc.ClassCore.cm_trans {X : Type} [AddCommGroup X] {N : ℕ} {x y z : X} (h : CongMod N x y) (h' : CongMod N y z) :
    CongMod N x z := by sorry
