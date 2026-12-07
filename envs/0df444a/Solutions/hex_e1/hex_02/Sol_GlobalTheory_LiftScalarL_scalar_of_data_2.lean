-- Prove2me | solution 2 for GlobalTheory.LiftScalarL.scalar_of_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:32:14.368628+00:00
-- url     : https://prove2.me/submissions/880dcab2-aa0b-4901-aa1b-43a40bd1cfa7

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_d8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOfClassSums
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Definitions.hex_44.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyDefiniteMass
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockNormMinorProductDeltaAtEmbeddingPosStatement
import Definitions.hex_c6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralTsumOfFactor
import Theorems.hex_ec.hex_c5.Thm_GlobalTheory_LiftScalarL_scalar_real
import Theorems.hex_4a.hex_f8.Thm_GlobalTheory_LiftScalarL_form_of_data
import Theorems.hex_b4.hex_65.Thm_GlobalTheory_LiftScalarL_inner_HW
import Theorems.hex_89.hex_96.Thm_GlobalTheory_LiftScalarL_vol_mul_nrm
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_9b.hex_55.Thm_GlobalTheory_AdelicScalar_HMod_mem
import Theorems.hex_86.hex_43.Thm_GlobalTheory_AdelicScalar_dOff_bound
import Theorems.hex_ab.hex_ae.Thm_GlobalTheory_AdelicScalar_one_le_dimK
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_3b.hex_3f.Thm_GlobalTheory_Mass_Levels_mass_levels
import Theorems.hex_7a.hex_aa.Thm_GlobalTheory_Proof_TotallyDefiniteMass_isTotDef_gram
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_99.hex_3e.Thm_GlobalTheory_T_fockNorm_minorProductDeltaAtEmbedding_pos
import Theorems.hex_3a.hex_b7.Thm_GlobalTheory_ThetaAllChar_covolOneExists
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows
open GlobalTheory GlobalTheory.LiftScalarL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
open Datum
namespace GlobalTheory.LiftScalarL
theorem _root_.solution {F : Face D A} (hS : SourceLevelLawC R F) (hI : InnerProductFormulaC R F) (hFo : FockCoefficientC R F)
    (hZ : FiniteZetaL R F) (hL : LevelIndexNormC R F) (hδ : RealLowestKTypeCoeffSquareIntegrable R) (hp : ∀ i, (Vc D i).IsPosDef) :
    ∃ a : Fin D.R.m → (D.what₂.LL →+* ℂ) → ℝ, (∀ i σ, 0 < a i σ) ∧
    ∀ i t σ s P cμ cη m ω BW f₀ f c io, IsLiftDataC R F i t σ s P cμ cη m ω BW f₀ f c io →
    ∀ (ν : Measure (GA D (Vc D i))) (𝓕 : Set (GA D (Vc D i))), IsMeasDef (Vc D i) (levV R i t P m) ν 𝓕 →
    ∀ (I : Type) [Fintype I] (y : I → Bridge.Gf (Vc D i)),
      Bridge.IsReps (Bridge.ratF (Vc D i)) (grpOf (Vc D i) (R.βV i) (datV i R.Pg (R.Q t) P m)) y →
    ∀ HV : HMod (Bridge.Gf (Vc D i) → c.W),
      HV.Is (Bridge.AdForms (Bridge.ratF (Vc D i)) c.coef.ρ (grpOf (Vc D i) (R.βV i) (datV i R.Pg (R.Q t) P m))
          (chrOf (Vc D i) (R.βV i) (datV i R.Pg (R.Q t) P m)))
        (Bridge.adInner (Bridge.ratF (Vc D i)) (grpOf (Vc D i) (R.βV i) (datV i R.Pg (R.Q t) P m)) y) →
    ∀ th, IsLift R i σ ω (ptAt R i σ BW f) c io ν 𝓕 HV th →
    ∀ ev, typePart R i σ t P ev ≠ ⊥ →
      ∃ (B : GlobalTheory.LFun.Fam D.host.E) (z : ℝ), GlobalTheory.LFun.IsSysParamD D (finS R t) D.R.r ev B ∧
        GlobalTheory.LFun.Converges (GlobalTheory.LFun.above D.host.E (finS R t : Set (HeightOneSpectrum (𝓞 D.host.F))))
          (GlobalTheory.LFun.twist B (GlobalTheory.LFun.val cμ)⁻¹) ((1 + (D.R.t : ℂ)) / 2) ∧ 0 < z ∧
        GlobalTheory.LFun.LSD D (finS R t) B cμ ((1 + (D.R.t : ℂ)) / 2) = (z : ℂ) ∧
        ∀ x ∈ typePart R i σ t P ev, th (LinearMap.adjoint th x) =
          ((a i σ * Module.finrank ℂ c.W * Nat.card P.H * z : ℝ) : ℂ) • x := by
  choose δ hδ0 hδ using hδ
  choose dl hdl0 hdl using GlobalTheory.T.fockNorm_minorProductDeltaAtEmbedding_pos D
  have hN : ∀ i σ, 0 < ∏ ρ, ((dimK _ _ (kapAt (Wc D i) σ ρ) : ℚ) : ℝ) := fun i σ =>
    Finset.prod_pos fun ρ _ => by exact_mod_cast one_pos.trans_le (one_le_dimK i σ ρ)
  have hM : ∀ i, 0 < GlobalTheory.Mass.unitaryMass D.sp.cm.sig (Vc D i).gram (GlobalTheory.Mass.Levels.latStab (Vc D i)) := fun i =>
    ((GlobalTheory.Mass.Levels.mass_levels D (Vc D i)).2.2.2.2.2.2 (GlobalTheory.Proof.TotallyDefiniteMass.isTotDef_gram D.sp.cm _ (D.sp.V_sig _) (hp i))).2.2
  have ha : ∀ i σ, 0 < (∏ ρ, ((dimK _ _ (kapAt (Wc D i) σ ρ) : ℚ) : ℝ)) * dl i σ * (∏ ρ, δ i σ ρ) *
      (GlobalTheory.Mass.unitaryMass D.sp.cm.sig (Vc D i).gram (GlobalTheory.Mass.Levels.latStab (Vc D i)) / dOff D ∅) := fun i σ =>
    mul_pos (mul_pos (mul_pos (hN i σ) (hdl0 i σ)) (Finset.prod_pos fun ρ _ => hδ0 i σ ρ)) (div_pos (hM i) (dOff_bound _).1)
  refine ⟨_, ha, ?_⟩
  intro i t σ s P cμ cη m ω BW f₀ f c io hd ν 𝓕 hν I _ y hy HV hV th hth ev hev
  refine (GlobalTheory.ThetaAllChar.covolOneExists (Vc D i) (Wc D i)).elim fun μ hμ => hμ.elim fun 𝓧 hμ => ?_
  have hw := (hd.1.models.νW i).1.2
  refine hw.1.elim fun θ hθ => (hw.2 θ hθ).1.elim fun Fr hFr => ((hw.2 θ hθ).2 Fr hFr).1.elim fun mR hmR => ?_
  refine hd.2.2.2.2.2.2.2.2.2.2.2.2.elim fun e he => he.elim fun w he => ?_
  refine (hZ i t σ s P cμ cη m ω BW f₀ f c io hd μ 𝓧 hμ ev hev).elim fun B hB => ?_
  have hL' := hL i t σ s P cμ cη m ω BW f₀ f c io hd
  have hvol := vol_mul_nrm R (hp i) hν hL'.1 (hL'.2 μ 𝓧 hμ)
  haveI : Nontrivial c.W := hd.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  haveI : Finite P.H := inferInstance
  have h1 : (0 : ℝ) < Module.finrank ℂ c.W := by exact_mod_cast Module.finrank_pos
  have h2 : (0 : ℝ) < Nat.card P.H := by exact_mod_cast Nat.card_pos
  refine (scalar_real th _ hev _ (mul_pos (mul_pos (ha i σ) h1) h2) _ hB.2.2.1.ne_zero fun y₁ hy₁ y₂ => ?_).elim
    fun z hz => ⟨B, z, hB.1, hB.2.2.1, hz.1, hz.2.1, hz.2.2⟩
  refine (form_of_data R hS hI hFo hd hν hμ hFr hmR hy HV hV th hth e he.1 (δ i σ)
    (fun ρ => (hδ i σ ρ Fr hFr (mR ρ) (hmR ρ) (e ρ) (he.1 ρ)).2) (inner_HW R hd.1.models.HW i σ) y₁ y₂ _
    (hB.2.2.2 _ hy₁ _ (HMod_mem (hd.1.models.HW i σ) y₂))).trans ?_
  rw [hdl, ← hvol]
  congr 1
  change _ = _ * GlobalTheory.LFun.LSD D (finS R t) B cμ ((1 + (D.R.t : ℂ)) / 2)
  generalize GlobalTheory.LFun.LSD D (finS R t) B cμ ((1 + (D.R.t : ℂ)) / 2) = L
  push_cast
  ring
end GlobalTheory.LiftScalarL
