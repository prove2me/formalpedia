-- Prove2me | solution 1 for GlobalTheory.SumDeg.exists_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:28:57.125635+00:00
-- url     : https://prove2.me/submissions/a5643792-bbbb-405f-86df-93485d314e06

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_e3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianSchemeStatement
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_20.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductDegenerationDataSum
import Theorems.hex_9f.hex_02.Thm_GlobalTheory_SumDeg_isSumDeg_sumPre
import Theorems.hex_55.hex_1a.Thm_GlobalTheory_SumDeg_psiEven
import Theorems.hex_3d.hex_fa.Thm_GlobalTheory_SumDeg_tauBimult
import Theorems.hex_ce.hex_93.Thm_GlobalTheory_SumDeg_psiIn_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_96.hex_bb.Thm_GlobalTheory_PowDegData_psiIn_top
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_c7.hex_4b.Thm_GlobalTheory_T_exists_product_principallyPolarised_abelianScheme
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumProd
open GlobalTheory GlobalTheory.SumDeg
namespace GlobalTheory.SumDeg
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D₁ D₂ : DegData R I),
    ∃ (D : DegData R I) (p₁ : D.toPre.P.A ⟶ D₁.toPre.P.A) (p₂ : D.toPre.P.A ⟶ D₂.toPre.P.A)
      (q₁ : D.toPre.X →+ D₁.toPre.X) (q₂ : D.toPre.X →+ D₂.toPre.X),
      IsSumDeg D.toPre D₁.toPre D₂.toPre p₁ p₂ q₁ q₂ := by
  intro R _ _ I D₁ D₂
  obtain ⟨P, a₁, a₂, hs, h⟩ := GlobalTheory.T.exists_product_principallyPolarised_abelianScheme _ D₁.toPre.P D₂.toPre.P
  have := hs.hom₁
  have := hs.hom₂
  have := hs.lim
  have l : ∀ (x : D₁.toPre.X × D₂.toPre.X) (J : Ideal R), D₁.toPre.PsiIn x.1 J →
      (sumPre D₁.toPre D₂.toPre P a₁ a₂ h).PsiIn x J := fun x J H => by
    have := psiIn_mul D₁.toPre D₂.toPre P a₁ a₂ h x J ⊤ H (PowDegData.psiIn_top D₂ x.2)
    rwa [Ideal.mul_top] at this
  have r : ∀ (x : D₁.toPre.X × D₂.toPre.X) (J : Ideal R), D₂.toPre.PsiIn x.2 J →
      (sumPre D₁.toPre D₂.toPre P a₁ a₂ h).PsiIn x J := fun x J H => by
    have := psiIn_mul D₁.toPre D₂.toPre P a₁ a₂ h x ⊤ J (PowDegData.psiIn_top D₁ x.1) H
    rwa [Ideal.top_mul] at this
  refine ⟨⟨sumPre D₁.toPre D₂.toPre P a₁ a₂ h, psiEven _ _ _ _ _ h D₁.psi_even D₂.psi_even,
    tauBimult _ _ _ _ _ h D₁.tau_bimult D₂.tau_bimult, fun x hx => ?_, fun n => ?_⟩, a₁, a₂, _, _,
    isSumDeg_sumPre D₁.toPre D₂.toPre P a₁ a₂ h⟩
  · by_cases h₁ : x.1 = 0
    · exact r x I (D₂.psi_pos _ fun h₂ => hx (Prod.ext h₁ h₂))
    · exact l x I (D₁.psi_pos _ h₁)
  · exact ((D₁.psi_tendsto n).prod (D₂.psi_tendsto n)).subset fun x hx =>
      ⟨fun H => hx (l x _ H), fun H => hx (r x _ H)⟩
end GlobalTheory.SumDeg
