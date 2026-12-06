-- Prove2me | Theorems.hex_28.hex_be.Thm_GlobalTheory_NormPullExp_exists_norm
-- name    : GlobalTheory.NormPullExp.exists_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:49:36.725487+00:00
-- url     : https://prove2.me/theorems/28be0b61-d6f8-57a8-ad82-aaccc166e039
-- title:
--   Norm Pull Exp: exists norm
-- statement:
--   The Norm Pull Exp construction uses the exists norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormalisedPullbackSectionExpandsFamily.lean#L128-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormalisedPullbackSectionExpandsFamily.lean#L128-L180

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalisedPullbackSectionExpandsFamily
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.NormPullExp
variable {S₁ S₂ S' Y : Scheme.{0}} {G₁ : Over S₁} {G₂ : Over S₂} {G' : Over S'} [GrpObj G₁] [IsCommMonObj G₁]
  [GrpObj G₂] [IsCommMonObj G₂] [GrpObj G'] [IsCommMonObj G']

theorem GlobalTheory.NormPullExp.exists_norm (L₁ : RigLB G₁) (L₂ : RigLB G₂) (L' : RigLB G') {F₁ : G'.left ⟶ G₁.left} {F₂ : G'.left ⟶ G₂.left}
    {e₁ : (𝟙_ (Over S')).left ⟶ (𝟙_ (Over S₁)).left} {e₂ : (𝟙_ (Over S')).left ⟶ (𝟙_ (Over S₂)).left}
    {w₁ : LB.Iso L'.L (L₁.L.pull F₁)} {w₂ : LB.Iso L'.L (L₂.L.pull F₂)} (hw₁ : PGen w₁) (hw₂ : PGen w₂)
    (he₁ : eSec G' ≫ F₁ = e₁ ≫ eSec G₁) (he₂ : eSec G' ≫ F₂ = e₂ ≫ eSec G₂)
    (r₁ : PMaps w₁ (K := PUnit) (fun _ => eSec G') (fun _ => eSec G₁) (fun _ => 1) L'.rig L₁.rig e₁)
    (r₂ : PMaps w₂ (K := PUnit) (fun _ => eSec G') (fun _ => eSec G₂) (fun _ => 1) L'.rig L₂.rig e₂)
    (a' : G'.left ⟶ G'.left) (a₁ : G₁.left ⟶ G₁.left) (ha₁ : a' ≫ F₁ = F₁ ≫ a₁) (h0 : eSec G' ≫ a' = eSec G')
    (ψ : Y ⟶ G'.left) (g₀ g₁ : Y ⟶ G₂.left) (hg₀ : ψ ≫ F₂ = g₀) (hg₁ : (ψ ≫ a') ≫ F₂ = g₁)
    (o : (𝟙_ (Over S')).left ⟶ Y) (ho : o ≫ ψ = eSec G') (a b : ℤ)
    (α₀ : LB.Gen (LB.LinComb L₁.L (K := Fin 2) ![𝟙 G₁.left, a₁] ![a, -b])) (hα : α₀.IsGen)
    (hc : LB.Gen.Corr L₁.L _ _ _ _ (LB.pullGen L₁.L _ _ α₀ (eSec G₁))
      (LB.mulGen L₁.L _ _ _ _ (rigPow G₁ L₁.L L₁.rig a) (rigPow G₁ L₁.L L₁.rig (-b)))) :
    ∃ u : LB.Gen (LB.LinComb L₂.L (K := Fin 2) ![g₀, g₁] ![a, -b]), u.IsGen ∧
      (∀ (Z : Scheme.{0}) (r : Z ⟶ (𝟙_ (Over S')).left) (z : Z) (J₂), Good L₂.L z J₂ →
        val u (r ≫ o) z J₂ = val L₂.rig (r ≫ e₂) z J₂ ^ (a - b)) ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J₁ J₂ J'), Good L₁.L z J₁ → Good L₂.L z J₂ → Good L'.L z J' →
        val u r z J₂ = val α₀ ((r ≫ ψ) ≫ F₁) z J₁ *
          (ratio w₁ w₂ (r ≫ ψ) z J₁ J₂ J' ^ a * ratio w₁ w₂ ((r ≫ ψ) ≫ a') z J₁ J₂ J' ^ (-b)) := by sorry
