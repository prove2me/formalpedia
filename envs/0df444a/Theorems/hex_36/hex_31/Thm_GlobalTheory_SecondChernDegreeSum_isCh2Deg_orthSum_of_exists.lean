-- Prove2me | Theorems.hex_36.hex_31.Thm_GlobalTheory_SecondChernDegreeSum_isCh2Deg_orthSum_of_exists
-- name    : GlobalTheory.SecondChernDegreeSum.isCh2Deg_orthSum_of_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:48:29.919774+00:00
-- url     : https://prove2.me/theorems/3631c4d1-386d-5469-bbbb-10d36eb236b1
-- title:
--   Second Chern Degree Sum: is Ch2 Deg orth Sum of exists
-- statement:
--   The Second Chern Degree Sum construction uses the is Ch2 Deg orth Sum of exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCh2DegOrthSumOfExists.lean#L343-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCh2DegOrthSumOfExists.lean#L343-L368

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_de.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitCokernelCoforkBiprodMap
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullRegCoverIsCInf
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompatStatement
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantMetricIsometricStatement
import Definitions.hex_9b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalSumPullbackIsometricStatement
import Definitions.hex_e1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCh2DegOrthSumOfExists
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory.SecondChernDegreeSum

theorem GlobalTheory.SecondChernDegreeSum.isCh2Deg_orthSum_of_exists (hex : GlobalTheory.Published.ArCalc → ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) [IsIntegral X], (∀ (Y : Scheme.{0}) (q : Y ⟶ Sp k) [IsIntegral Y], IsArithVar q 1 → Nonempty (RegCover q)) → IsArithVar p 1 → ∀ (E : X.Modules) (r : ℕ) (h : VMetric p E r), h.IsCInfNorm → ∃ a, h.IsCh2Deg a) : GlobalTheory.Published.ArCalc → ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) [IsIntegral X], (∀ (Y : Scheme.{0}) (q : Y ⟶ Sp k) [IsIntegral Y], IsArithVar q 1 → Nonempty (RegCover q)) → IsArithVar p 1 → ∀ (E₁ E₂ : X.Modules) (r s : ℕ) (h₁ : VMetric p E₁ r) (h₂ : VMetric p E₂ s) (a b : ℝ), h₁.IsCInfNorm → h₂.IsCInfNorm → h₁.IsCh2Deg a → h₂.IsCh2Deg b → (h₁.orthSum h₂).IsCh2Deg (a + b) := by sorry
