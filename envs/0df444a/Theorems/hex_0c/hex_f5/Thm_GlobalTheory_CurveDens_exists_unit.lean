-- Prove2me | Theorems.hex_0c.hex_f5.Thm_GlobalTheory_CurveDens_exists_unit
-- name    : GlobalTheory.CurveDens.exists_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:12:11.72279+00:00
-- url     : https://prove2.me/theorems/0cf5ceb4-b569-5a7f-8ac4-f0eb44af6116
-- title:
--   Curve Dens: exists unit
-- statement:
--   The Curve Dens construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetMetricRestrictionVanishingLocus.lean#L107-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetMetricRestrictionVanishingLocus.lean#L107-L137

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_8b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricRestrictionVanishingLocus
import Theorems.hex_40.hex_07.Thm_GlobalTheory_ExtendLineBundle_exists_unit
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
variable {V L Q L' : X.Modules} {l : L ⟶ V} {m : V ⟶ Q} {w : l ≫ m = 0} {l' : L' ⟶ V}

theorem GlobalTheory.CurveDens.exists_unit [IsIntegral Z] (hS : (ShortComplex.mk l m w).ShortExact) (hL' : IsVB L' 1)
    (hl' : IsSubbundle l') (i : Z ⟶ X) (hv : VanishesAt (l' ≫ m) (i (genericPoint Z)))
    (a : VBExt.AdaptedChart (ShortComplex.mk l m w) 1 1) (c : Chart L' 1) :
    ∃ (u : (Γ(Z, i ⁻¹ᵁ (a.U ⊓ c.U)))ˣ) (α β : Γ(X, a.U ⊓ c.U)),
      u.val = i.app _ α ∧ i.app _ β = 0 ∧
      l'.app _ (resM L' inf_le_right (c.e 0)) =
        α • resM V inf_le_left (l.app a.U (a.e 0)) + β • resM V inf_le_left (a.t 0) := by sorry
