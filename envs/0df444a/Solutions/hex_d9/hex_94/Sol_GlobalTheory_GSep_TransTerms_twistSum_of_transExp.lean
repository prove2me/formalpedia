-- Prove2me | solution 1 for GlobalTheory.GSep.TransTerms.twistSum_of_transExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T04:07:50.590427+00:00
-- url     : https://prove2.me/submissions/4e602c32-9255-47f7-b91e-406bcbdee0e5

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFConstMul
import Definitions.hex_be.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotTwistSumZeroFamily
import Definitions.hex_13.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedAdicSumTermsOfFractionFieldSumStatement
import Definitions.hex_bf.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFCompEquiv
import Definitions.hex_42.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelKilledCharOfTorusLabelStatement
import Definitions.hex_3e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberExistsTermsTorusTranslateStatement
import Definitions.hex_be.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTorusTranslationExponentAffineStatement
import Definitions.hex_4c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSumExponentsDifferAffineTwoMembers
import Theorems.hex_7c.hex_10.Thm_GlobalTheory_GSep_TransTerms_sum_terms
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_e8.hex_dc.Thm_GlobalTheory_GSep_GMem_yK_th_ne_zero
import Theorems.hex_d3.hex_b3.Thm_GlobalTheory_GSep_TwistModel_exists_yy
import Theorems.hex_97.hex_d6.Thm_GlobalTheory_GSep_TwistModel_yK_th_ne_zero
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_2f.hex_7c.Thm_GlobalTheory_Poinc_Sep_UMem_exists_yy
import Theorems.hex_53.hex_80.Thm_GlobalTheory_Poinc_Sep_UMem_yK_th_ne_zero
import Theorems.hex_25.hex_74.Thm_GlobalTheory_Poinc_Sep_sumF_const_mul
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_7e.hex_f9.Thm_GlobalTheory_T_exists_level_killed_char_of_torus_label
import Theorems.hex_d5.hex_76.Thm_GlobalTheory_T_thetaMember_exists_terms_torus_translate
import Theorems.hex_82.hex_23.Thm_GlobalTheory_T_twistedAdicSum_terms_of_fractionField_sum
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.TransTerms
namespace GlobalTheory.GSep.TransTerms
theorem _root_.solution {I : Type} {X₁ : GSet} {z₁ : X₁.M.Z} {act : I → (X₁.ρ.P.A ⟶ X₁.ρ.P.A)}
    {x₀ : X₁.S.Gam} (hd : X₁.M.Div X₁.S.th x₀ z₁) (sg : ℤˣ)
    {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {ev : X₁.M.Z.presheaf.stalk z₁ →+* V}
    {X : Type} [AddCommGroup X] {t : X → V} {δ : I → X → X} (𝔪 : GMem X₁ z₁ act V ev X t δ)
    (hW : ∀ (τ : X₁.S.Gam) (χ : Multiplicative 𝔪.D.toPre.X →* (FractionRing V)ˣ), TorChar 𝔪 τ χ →
      ∀ a mu, 𝔪.YY a mu → ((χ (Multiplicative.ofAdd (𝔪.e₈ mu)) : (FractionRing V)ˣ) : FractionRing V) =
        𝔪.yK (algebraMap X₁.o₁ X₁.S.R (X₁.S.ζ ^ (X₁.S.r * X₁.S.N * (((sg : ℤˣ) : ℤ) • eStd X₁.S.g _ τ a).val))))
    {C : Type} (lab : C → X₁.S.Gam) (hlab : ∀ c, lab c ∈ X₁.S.HH X₁.M z₁) (T : X → C → V)
    (hT : 𝔪.Terms x₀ lab T) (c : C) (τ : X₁.S.Gam) (hτ : τ ∈ X₁.S.TT X₁.M z₁) (e : ℕ)
    (hE : TransExp 𝔪 x₀ (lab c) τ e) : TwistSum X₁ z₁ act x₀ 𝔪 lab T sg c τ e := by
  obtain ⟨χ, hχ1, hχ2⟩ := GlobalTheory.T.exists_level_killed_char_of_torus_label I X₁ z₁ act V ev X t δ 𝔪 τ hτ
  obtain ⟨T', hT'⟩ := GlobalTheory.T.thetaMember_exists_terms_torus_translate I X₁ z₁ act x₀ hd V ev X t δ 𝔪 C lab hlab T hT c τ hτ
  have hprop := hE χ ⟨hχ1, hχ2⟩ C lab T hT c rfl Unit _ T' hT' () rfl
  have hsum := sumF_const_mul (𝔪.yK (algebraMap X₁.o₁ X₁.S.R (X₁.S.ζ ^ e)))
    (sum_terms 𝔪 (fun _ : Unit => lab c + τ) T' hT' ())
  refine GlobalTheory.T.twistedAdicSum_terms_of_fractionField_sum I X₁ z₁ act V ev X t δ 𝔪 x₀ C lab T sg c τ χ e
    (GlobalTheory.GSep.TwistModel.yK_th_ne_zero 𝔪 hd) (GlobalTheory.GSep.TwistModel.exists_yy 𝔪) (hW τ χ ⟨hχ1, hχ2⟩) ?_
  convert hsum using 1
  funext mu
  rw [← _root_.mul_assoc, hprop mu, _root_.mul_assoc]
end GlobalTheory.GSep.TransTerms
