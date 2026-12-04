-- Prove2me | Theorems.hex_23.hex_ba.Thm_GlobalTheory_HkIntegral_PullScalar_exists_gen_of_rep
-- name    : GlobalTheory.HkIntegral.PullScalar.exists_gen_of_rep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:51:30.8972+00:00
-- url     : https://prove2.me/theorems/23ba3021-9dcd-5ad1-9e26-3f4e0c3032d8
-- title:
--   Pull Scalar: exists gen of rep
-- statement:
--   The Pull Scalar construction uses the exists gen of rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralScalarOfPulledBackGeneratorExtendsModel.lean#L67-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralScalarOfPulledBackGeneratorExtendsModel.lean#L67-L93

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValVEqOneIntegralGenerators
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SabMapOfIsoOfExtendGen
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_29.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralScalarOfPulledBackGeneratorExtendsModel
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.HkIntegral GlobalTheory.HkIntegral.PullScalar
open TopologicalSpace IsLocalRing
variable {A X : Scheme.{0}} {W : A.Opens} {v w : PtUnit A}

theorem GlobalTheory.HkIntegral.PullScalar.exists_gen_of_rep {M : LB X} (hM : M.IsLB) (d : A ⟶ X) {Λ : Type} (W : Λ → A.Opens) (hW : ∀ x, ∃ κ, x ∈ W κ)
    (v : M.ι → Λ → PtUnit A) (hv : ∀ i κ, Rep (d ⁻¹ᵁ M.U i ⊓ W κ) (v i κ))
    (ht : ∀ (y : A) i i' κ κ', d y ∈ M.U i → d y ∈ M.U i' → y ∈ W κ → y ∈ W κ' →
      v i κ _ (𝟙 A) y = gm d y _ (M.g i i') * v i' κ' _ (𝟙 A) y) :
    ∃ r : LB.Gen (M.pull d), r.IsGen ∧ ∀ (Y : Scheme.{0}) (f : Y ⟶ A) (y : Y) i κ, d (f y) ∈ M.U i → f y ∈ W κ →
      gm f y ((M.pull d).U fun _ => i) (r.s fun _ => i) = v i κ Y f y := by sorry
