-- Prove2me | Theorems.hex_3c.hex_a3.Thm_GlobalTheory_RiemannConst_eventually_im_form_eq
-- name    : GlobalTheory.RiemannConst.eventually_im_form_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:09:36.126172+00:00
-- url     : https://prove2.me/theorems/3ca38d76-128f-58d5-af07-bb6b584d7358
-- title:
--   Riemann Const: eventually im form eq
-- statement:
--   The Riemann Const construction uses the eventually im form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicAbelianLogarithm.lean#L41-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicAbelianLogarithm.lean#L41-L123

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_f4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicSectionContinuousLimitStatement
import Definitions.hex_36.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianContinuousCoordsStatement
import Definitions.hex_92.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAbelianLogarithm
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open scoped ContDiff
open scoped CategoryTheory.Obj MonObj
open GlobalTheory GlobalTheory.RiemannConst

theorem GlobalTheory.RiemannConst.eventually_im_form_eq : ∀ (X : Scheme.{0}) (P : PPAS X) (m : ℕ) (B : Set (Fin m → ℂ)) (y : (Fin m → ℂ) → (Sp ℂ ⟶ X)) (b₀ : Fin m → ℂ) (d : ∀ b, P.RiemannData (y b)) (ε : (Fin m → ℂ) × (Fin P.g → ℂ) → (Sp ℂ ⟶ P.A.left)) (T : (Fin m → ℂ) → ((Fin P.g → ℂ) ≃L[ℂ] (Fin P.g → ℂ))) (l l' : (Fin m → ℂ) → (Fin P.g → ℂ)), IsOpen B → b₀ ∈ B → IsHolTo (B ×ˢ Set.univ) ε → (∀ b ∈ B, ∀ z, ε (b, z) = ((d b).u.ex (T b z)).left ≫ (d b).φ) → ContinuousOn l B → ContinuousOn l' B → (∀ b ∈ B, T b (l b) ∈ (d b).u.Λ ∧ T b (l' b) ∈ (d b).u.Λ) → ∀ᶠ b in nhds b₀, (HermFrame.form (d b).H (T b (l b)) (T b (l' b))).im = (HermFrame.form (d b₀).H (T b₀ (l b₀)) (T b₀ (l' b₀))).im := by sorry
