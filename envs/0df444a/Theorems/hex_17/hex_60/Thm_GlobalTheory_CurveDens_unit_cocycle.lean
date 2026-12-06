-- Prove2me | Theorems.hex_17.hex_60.Thm_GlobalTheory_CurveDens_unit_cocycle
-- name    : GlobalTheory.CurveDens.unit_cocycle
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:17:43.977579+00:00
-- url     : https://prove2.me/theorems/1760e9ae-99fc-5148-b551-1010410aa443
-- title:
--   Curve Dens: unit cocycle
-- statement:
--   The Curve Dens construction uses the unit cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetMetricRestrictionVanishingLocus.lean#L139-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetMetricRestrictionVanishingLocus.lean#L139-L219

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_8b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricRestrictionVanishingLocus
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_00.hex_e0.Thm_GlobalTheory_CurveDens_IsDens_sub
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub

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

theorem GlobalTheory.CurveDens.unit_cocycle (hS : (ShortComplex.mk l m w).ShortExact) (i : Z ⟶ X)
    {a a₂ : VBExt.AdaptedChart (ShortComplex.mk l m w) 1 1} {c c₂ : Chart L' 1}
    {u : (Γ(Z, i ⁻¹ᵁ (a.U ⊓ c.U)))ˣ} {u₂ : (Γ(Z, i ⁻¹ᵁ (a₂.U ⊓ c₂.U)))ˣ}
    {α β : Γ(X, a.U ⊓ c.U)} {α₂ β₂ : Γ(X, a₂.U ⊓ c₂.U)}
    (hu : u.val = i.app _ α) (hu₂ : u₂.val = i.app _ α₂) (hβ₂ : i.app _ β₂ = 0)
    (e : l'.app _ (resM L' inf_le_right (c.e 0)) =
      α • resM V inf_le_left (l.app a.U (a.e 0)) + β • resM V inf_le_left (a.t 0))
    (e₂ : l'.app _ (resM L' inf_le_right (c₂.e 0)) =
      α₂ • resM V inf_le_left (l.app a₂.U (a₂.e 0)) + β₂ • resM V inf_le_left (a₂.t 0))
    (z : Z) (hz : i z ∈ a.U ⊓ c.U) (hz₂ : i z ∈ a₂.U ⊓ c₂.U) :
    gm (𝟙 Z) z _ u = gm (𝟙 Z ≫ i) z _ ((det L 1).g a.sub a₂.sub) *
      (gm (𝟙 Z ≫ i) z _ ((det L' 1).g c c₂))⁻¹ * gm (𝟙 Z) z _ u₂ := by sorry
