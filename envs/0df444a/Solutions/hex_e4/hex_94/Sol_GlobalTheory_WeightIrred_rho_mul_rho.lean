-- Prove2me | solution 1 for GlobalTheory.WeightIrred.rho_mul_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:29.803135+00:00
-- url     : https://prove2.me/submissions/9333ea36-e1e6-47d8-9cc7-a66db7e933a4

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_17.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LinearIndependentOfCommSmul
import Definitions.hex_7e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceIrreducibleResidue
import Theorems.hex_4f.hex_6b.Thm_GlobalTheory_WeightIrred_matrix_mul_of_comp
import Theorems.hex_ae.hex_84.Thm_GlobalTheory_WeightIrred_pt_pow
import Theorems.hex_8e.hex_af.Thm_GlobalTheory_WeightIrred_weil_level
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaReal_UnivBasis_unique
import Theorems.hex_1f.hex_ce.Thm_GlobalTheory_ThetaReal_act_act
import Theorems.hex_3d.hex_c0.Thm_GlobalTheory_ThetaReal_sum_iff
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_04.hex_af.Thm_GlobalTheory_thetaGrp_acts_linearly
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.WeightIrred
open ThetaReal GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
namespace GlobalTheory.WeightIrred
theorem _root_.solution (hL : Laws) [hA : ArithBase o Ω] (ρ : S.Real) (a b : S.Gam) :
    S.ρ a * S.ρ b =
      S.ζ ^ (S.r * S.N * (S.r • eStd S.g _ a b).val * ((S.N + 1) / 2)) • S.ρ (a + b) := by
  have := ρ.P.isAb.comm
  let φ : o →+* Γ((baseOver (Sp S.R)).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of S.R)).inv.hom.comp (algebraMap o S.R)
  have hφ : Function.Injective φ :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of S.R)).inv).1.comp
      fun b b' h => hA.inj (congrArg Subtype.val h)
  obtain ⟨u, hu, -⟩ := GlobalTheory.thetaGrp_acts_linearly hL.globalFns _ ρ.P S.N (baseOver (Sp S.R))
  have hodd : Odd S.N := by rw [ρ.N_eq]; exact ρ.n_odd.pow.pow
  have act : ∀ a v, IsActOf ρ.P.A ρ.P.L S.N (ρ.U a) (SecM.toSec ρ.P.A v) (SecM.toSec ρ.P.A (u (ρ.U a) v)) :=
    fun a v => (hu _ _ _).2 rfl
  obtain ⟨c, hc⟩ : IsUnit (algebraMap o S.R (S.ζ ^ (S.r * S.N * (S.r • eStd S.g _ a b).val))) :=
    ((S.prim.isUnit (pow_ne_zero _ (NeZero.ne (S.r * S.N)))).pow _).map _
  have weil := weil_level hL ρ a b c hc
  have hc' : (unitOn c).val = φ (S.ζ ^ (S.r * S.N * (S.r • eStd S.g _ a b).val)) :=
    congrArg (Scheme.ΓSpecIso (CommRingCat.of S.R)).inv.hom hc
  let s : S.J → SecM ρ.P.A ρ.P.L S.N (baseOver (Sp S.R)) := fun i => SecM.ofSec ρ.P.A (ρ.s i)
  have hs : ∀ a i, u (ρ.U a) (s i) = ∑ l, φ (S.ρ a l i) • s l := fun a i =>
    (sum_iff _ s fun l => φ (S.ρ a l i)).1 (ρ.U_act a i _ (act a (s i)))
  refine matrix_mul_of_comp φ s (fun c c' h => ?_) (hs a) (hs b) (hs (a + b)) fun i => ?_
  · have := (ρ.s_basis (SecM.toSec ρ.P.A (∑ l, φ (c l) • s l))).unique
      ((sum_iff _ s fun l => φ (c l)).2 rfl) ((sum_iff _ s fun l => φ (c' l)).2 h)
    exact funext fun l => hφ (congrFun this l)
  · have := act_act hL.globalFns ρ.P.isAb ρ.P.isLB hodd (pt_pow ρ b) (ρ.U_sym a) (ρ.U_sym b)
      (by rw [← ρ.pt_add, ← smul_add, add_comm]; exact ρ.U_sym (a + b)) weil (act b (s i)) (act a _)
      (act (a + b) (s i))
    refine this.trans (congrArg (· • _) ?_)
    rw [pow_mul S.ζ (_ * _), map_pow φ, ← hc']
    exact Units.val_pow_eq_pow_val _ _
end GlobalTheory.WeightIrred
