-- Prove2me | Theorems.hex_28.hex_e1.Thm_GlobalTheory_LB_SheafModel_hom_app_eq_smul
-- name    : GlobalTheory.LB.SheafModel.hom_app_eq_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:28:27.493812+00:00
-- url     : https://prove2.me/theorems/28e17ed2-6f5a-5713-8071-7ab5b834152d
-- title:
--   Sheaf Model: hom app eq smul
-- statement:
--   The Sheaf Model construction uses the hom app eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/TwistingSheafQuasicoherentLocallyFree.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/TwistingSheafQuasicoherentLocallyFree.lean#L19-L30

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.LB GlobalTheory.LB.SheafModel
variable {X : Scheme.{0}} {L : LB X}

theorem GlobalTheory.LB.SheafModel.hom_app_eq_smul {F : X.Modules} (φ : unitMod X ⟶ F) (V : X.Opens) (a : Γ(X, V)) :
    φ.app V a = a • F.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (φ.app ⊤ (1 : Γ(X, ⊤))) := by sorry
