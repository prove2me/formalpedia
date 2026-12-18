-- Prove2me | Theorems.hex_1e.hex_38.Thm_P2M_GlobalTheory_GSep_TwistSum__val_stalkHom_d4f74f5faa0d
-- name    : P2M_GlobalTheory_GSep_TwistSum__val_stalkHom_d4f74f5faa0d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:08:09.448074+00:00
-- url     : https://prove2.me/theorems/1e3867a1-0dab-5dad-a6f2-a0e5d2073d65
-- title:
--   P2 M Global Theory GSep Twist Sum  val stalk Hom d4f74f5faa0d: P2 M Global Theory GSep Twist Sum  val stalk Hom d4f74f5faa0d
-- statement:
--   The P2 M Global Theory GSep Twist Sum  val stalk Hom d4f74f5faa0d construction uses the P2 M Global Theory GSep Twist Sum  val stalk Hom d4f74f5faa0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedAdicSumTermsOfFractionFieldSum.lean#L19-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedAdicSumTermsOfFractionFieldSum.lean#L19-L42

import Mathlib
import Definitions.hex_08.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumIOfSumFMul
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_4e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedAdicSumTermsOfFractionFieldSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_7c.hex_d3.Thm_P2M_GlobalTheory_Poinc_TwistSum__val_stalkHom_5f8bd0c4eda0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.TwistSum₂

theorem P2M_GlobalTheory_GSep_TwistSum__val_stalkHom_d4f74f5faa0d (X₁ : GlobalTheory.GSep.GSet) (z₁ : X₁.M.Z) {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V]
    (ev : X₁.M.Z.presheaf.stalk z₁ →+* V) [IsLocalHom ev] (a : X₁.M.Z.presheaf.stalk z₁) :
    X₁.M.val (jK V ≫ spMap ev ≫ X₁.M.Z.fromSpecStalk z₁) (X₁.M.stalkHom z₁ a) =
      algebraMap V (FractionRing V) (ev a) := by sorry

alias «GlobalTheory».«GSep».«TwistSum₂».«val_stalkHom» := P2M_GlobalTheory_GSep_TwistSum__val_stalkHom_d4f74f5faa0d
