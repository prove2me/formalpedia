-- Prove2me | Theorems.hex_27.hex_41.Thm_GlobalTheory_CurveDens_app_eq_zero_of_vanishesAt
-- name    : GlobalTheory.CurveDens.app_eq_zero_of_vanishesAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:12:37.883615+00:00
-- url     : https://prove2.me/theorems/27410b68-24e1-54c9-8b64-a71cb07625f7
-- title:
--   Curve Dens: app eq zero of vanishes At
-- statement:
--   The Curve Dens construction uses the app eq zero of vanishes At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetMetricRestrictionVanishingLocus.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetMetricRestrictionVanishingLocus.lean#L60-L70

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_8b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricRestrictionVanishingLocus
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurveDens
variable {X Z : Scheme.{0}}

theorem GlobalTheory.CurveDens.app_eq_zero_of_vanishesAt [IsIntegral Z] {F Q : X.Modules} {s : F ⟶ Q} (i : Z ⟶ X)
    (hv : VanishesAt s (i (genericPoint Z))) {U : X.Opens} {t : Γ(F, U)} {e : Γ(Q, U)} {b : Γ(X, U)}
    (he : IsFrame fun _ : Fin 1 => e) (hs : s.app U t = b • e) : i.app U b = 0 := by sorry
