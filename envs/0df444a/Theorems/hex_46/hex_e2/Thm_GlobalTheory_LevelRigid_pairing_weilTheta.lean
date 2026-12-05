-- Prove2me | Theorems.hex_46.hex_e2.Thm_GlobalTheory_LevelRigid_pairing_weilTheta
-- name    : GlobalTheory.LevelRigid.pairing_weilTheta
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:37:55.152577+00:00
-- url     : https://prove2.me/theorems/46e2ea5f-4d4d-54bb-a14b-51d8571b1da7
-- title:
--   Level Rigid: pairing weil Theta
-- statement:
--   The Level Rigid construction uses the pairing weil Theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/PairingIsoPullback.lean#L381-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/PairingIsoPullback.lean#L381-L386

import Mathlib
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PairingIsoPullback
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelRigid
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj

theorem GlobalTheory.LevelRigid.pairing_weilTheta (hW : Out.WeilSt) {S X : Scheme.{0}} [IsLocallyNoetherian S] (hX : Subsingleton X)
    (B : Out.PolAV S) (θ : B.A ≅ B.A) (hθ : IsMonHom θ.hom) (wθ : LB.Iso B.L (B.L.pull θ.hom.left))
    (hwθ : wθ.IsGen) {t : X ⟶ S} (n : ℕ) (x y : Over.mk t ⟶ B.A) (hx : x ^ n = 1) (hy : y ^ n = 1)
    (c : Γ(X, ⊤)ˣ) (h : Out.WeilIs B.A B.L n (x ≫ θ.hom) (y ≫ θ.hom) c) : Out.WeilIs B.A B.L n x y c := by sorry
