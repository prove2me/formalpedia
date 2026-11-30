-- Prove2me | solution 1 for GlobalTheory.norm_nullVal_eq_norm_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:04:15.397352+00:00
-- url     : https://prove2.me/submissions/b720d263-17f9-4a4f-9852-c9841187f35c

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormGenEqConstMul
import Definitions.hex_07.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormNullValEqNormTheta
import Theorems.hex_4e.hex_6b.Thm_GlobalTheory_NullNorm_core
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_7a.hex_b8.Thm_GlobalTheory_ConstNorm_norm_gen_eq_const_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open NullNorm
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty) (i : Fin Fu.n) (Pm : (Fu.Di i).La →+ (Fin g → ℂ)) (Hm : Matrix (Fin g) (Fin g) ℂ) (χl : (Fin g → ℂ) → ℂ) (fr : Xo.univ.t.PP.L.ι → (Fin g → ℂ) → ℂ) (θ : (Fin g → ℂ) → ℂ) (y : FrPt Xo c (CAt σ)), IsPeriod (Fu.Di i) ty Pm → AHFrame Fu i Pm Hm χl fr → y.x = Fu.u i Pm → IsFnOf Fu i Pm fr y.x y.s θ → ∀ (N : ℕ), Odd N → ∀ (p : ptO Xo y.x ⟶ Xo.univ.t.G) (z : Fin g → ℂ) (w : CAt σ), p ^ (N ^ 2) = 1 → p.left = (Fu.ex i Pm z).left → IsNullVal Xo c N y p w → ‖toC w‖ = ‖θ ((N : ℂ) • z)‖ * Real.exp (-(Real.pi / 2) * (hermForm Hm ((N : ℂ) • z) ((N : ℂ) • z)).re) := by
  intro E _ _ _ H Dw l Xo c σ g ty Fu i Pm Hm χl fr θ y hP hA hy hθ N hN p z w hp hpz hw
  obtain ⟨x, y₁, y₂, y₃, y₄, y₅, s, y₆⟩ := y
  dsimp only at hy
  subst hy
  obtain rfl : p = Fu.ex i Pm z := Over.OverMorphism.ext hpz
  obtain ⟨F, hF, hw⟩ := hw
  have hI := GlobalTheory.ConstNorm.norm_gen_eq_const_mul E H Dw l Xo _ g ty Fu i Pm Hm χl fr hP hA (Fin 2)
  obtain ⟨-, -, -, -, hne, -, h0, hper⟩ := hA
  have z₀ : ∀ v, hermForm Hm 0 v = 0 := fun v => by simp [hermForm]
  refine core Xo.univ.t.PP (Fu.u i Pm) (Fu.ex i Pm) (Fu.ex_add i Pm hP)
    (fun j v => ‖fr j v‖ * Real.exp (Real.pi / 2 * (hermForm Hm v v).re))
    (fun j v h => mul_pos (norm_pos_iff.2 (hne j v h)) (Real.exp_pos _)) (fun j h => ?_) (fun j a ha h => ?_) hI
    hN.pos.ne' s (fun v => ‖θ v‖ * Real.exp (-(Real.pi / 2) * (hermForm Hm v v).re)) (fun j v h => ?_) z hp w F hF hw
  · rw [z₀, h0 j h]; simp
  · obtain ⟨b, rfl⟩ := (Fu.ex_ker i Pm hP a).1 ha
    obtain ⟨u, e⟩ := hper b j 0
    rw [e h, z₀, z₀, norm_mul, norm_mul, u, Complex.norm_exp, zero_add]
    have : ((Real.pi : ℂ) * 0 + (Real.pi : ℂ) / 2 * hermForm Hm (Pm b) (Pm b)).re =
        Real.pi / 2 * (hermForm Hm (Pm b) (Pm b)).re := by
      rw [mul_zero, zero_add, ← Complex.re_ofReal_mul]; push_cast; rfl
    rw [this]; simp [mul_comm]
  · have e := hθ j v (Out.ptSecT Xo.univ.t.G (Fu.ex i Pm v)).left
      (congrArg (·.left) (lift_snd (𝟙 _) (Fu.ex i Pm v))) (congrArg (·.left) (lift_fst (𝟙 _) (Fu.ex i Pm v))) h
    refine (congrArg norm e).trans ?_
    rw [norm_mul, _root_.mul_mul_mul_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, _root_.mul_one]
end GlobalTheory
