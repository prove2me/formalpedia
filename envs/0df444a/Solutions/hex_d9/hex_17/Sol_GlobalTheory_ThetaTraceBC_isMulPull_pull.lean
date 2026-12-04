-- Prove2me | solution 1 for GlobalTheory.ThetaTraceBC.isMulPull_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:50:37.477781+00:00
-- url     : https://prove2.me/submissions/ccfc5df9-95a8-4683-a0d3-d3907577fc75

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIff
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f4.hex_13.Thm_GlobalTheory_TorsionFixedAut_exists_gen_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_1c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen_pull
import Theorems.hex_bd.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_pullRel
import Theorems.hex_18.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mul_whisk
import Theorems.hex_2e.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_twist_pull
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_98.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of_pull
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_15.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_whisk_snd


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
open GlobalTheory GlobalTheory.ThetaTraceBC
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A}
namespace GlobalTheory.ThetaTraceBC
theorem _root_.solution {N : ℕ} {T T' : Over S} (σ : T' ⟶ T) {s : LB.Sec (LPow A L.L 1 T)}
    {s' : LB.Sec (LPow A L.L 1 T')} {s₁ : LB.Sec (LPow A L.L ((N : ℤ) ^ 2) T)} (hs : PullRel L.L 1 (σ ▷ A) s s')
    (h : IsMulPull A L N s s₁) : ∃ s₁', IsMulPull A L N s' s₁' ∧ PullRel L.L _ (σ ▷ A) s₁ s₁' := by
  obtain ⟨α₀, α, g₀, n₀, cα, tw⟩ := h
  have e1 : (σ ▷ A).left ≫ (snd T A).left = (snd T' A).left := by rw [← Over.comp_left, whisk_snd]
  have e2 : (σ ▷ A).left ≫ (snd T A ^ N).left = (snd T' A ^ N).left := by
    rw [← Over.comp_left, MonObj.comp_pow, whisk_snd]
  have eα : ∀ kk, (![(snd T' A).left, (snd T' A ^ N).left] : Fin 2 → _) kk =
      (σ ▷ A).left ≫ (![(snd T A).left, (snd T A ^ N).left] : Fin 2 → _) kk := by
    intro kk; fin_cases kk
    · exact e1.symm
    · exact e2.symm
  obtain ⟨α', -, hα'⟩ := exists_gen_pull (L := L.L) _ _ α (σ ▷ A).left _ eα
  obtain ⟨s₁', hs₁'⟩ := exists_pullRel L.L ((N : ℤ) ^ 2) (σ ▷ A) (whiskerRight_snd σ A) s₁
  refine ⟨s₁', ⟨α₀, α', g₀, n₀, ?_, ?_⟩, hs₁'⟩
  · refine corr_of_val L.isLB fun y J hJ => ?_
    rw [val_of_pull eα hα' _ y hJ, val_corr hJ cα, val_pull hJ, val_pull hJ, Category.id_comp, Category.id_comp, e1]
  · exact twist_pull (σ ▷ A) (whiskerRight_snd σ A) (mul_whisk σ N) hα' hs hs₁' tw
end GlobalTheory.ThetaTraceBC
