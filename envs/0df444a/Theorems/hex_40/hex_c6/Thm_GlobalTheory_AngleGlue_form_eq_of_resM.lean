-- Prove2me | Theorems.hex_40.hex_c6.Thm_GlobalTheory_AngleGlue_form_eq_of_resM
-- name    : GlobalTheory.AngleGlue.form_eq_of_resM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:17:32.743483+00:00
-- url     : https://prove2.me/theorems/40c6f2c7-972e-5a48-abeb-922caccfb169
-- title:
--   Angle Glue: form eq of res M
-- statement:
--   The Angle Glue construction uses the form eq of res M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsC1DensityForLinePair.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsC1DensityForLinePair.lean#L33-L41

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_82.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtDelApply
import Definitions.hex_9d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngleFormFrameIndep
import Definitions.hex_23.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsC1DensityForLinePair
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AngleGlue
open GlobalTheory.Twist (resM app_resM)
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
  {E L L' : X.Modules} {r : ℕ} (h : Met p σ E r)

theorem GlobalTheory.AngleGlue.form_eq_of_resM {U U₂ W : X.Opens} (hW : W ≤ U) (hW₂ : W ≤ U₂) (x₁ x₂ : Γ(E, U))
    (y₁ y₂ : Γ(E, U₂)) (f₁ f₂ : Γ(X, W)) (e₁ : resM E hW₂ y₁ = f₁ • resM E hW x₁)
    (e₂ : resM E hW₂ y₂ = f₂ • resM E hW x₂) (z : CxPts p σ) (hz : z ∈ ptsIn p σ W) :
    h.form y₁ y₂ z = ev p σ W f₁ z * starRingEnd ℂ (ev p σ W f₂ z) * h.form x₁ x₂ z := by sorry
