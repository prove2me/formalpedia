-- Prove2me | solution 1 for PositivityTheory.RgJS.unit_exponent_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:07:00.193387+00:00
-- url     : https://prove2.me/submissions/0c3e6ad4-8654-41c2-b72d-12d6b2707aaf

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_43.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsoluteCharacterNorms_UnitExponentHolds
import Theorems.hex_cb.hex_95.Thm_PositivityTheory_RgJS_UnitExponent_log_norm_zc
import Theorems.hex_55.hex_56.Thm_PositivityTheory_RgJS_UnitExponent_norm_absChar_zc
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_72.hex_54.Thm_GlobalTheory_CompanionTheory_CuspFinGL_cuspFormsBoundedGL
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_c1.hex_66.Thm_GlobalTheory_CuspRep_CG_twist_mul
import Theorems.hex_85.hex_49.Thm_GlobalTheory_CuspRep_Central_exists_hasCentral
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_CuspRep_CuspSub_twist_mul
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_70.hex_6c.Thm_GlobalTheory_Mem_Chr_CharModel_absChar_isAbsPow
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix
open PositivityTheory PositivityTheory.RgJS
open UnitExponent
namespace PositivityTheory.RgJS
theorem _root_.solution : UnitEx := by
  intro E _ _ _
  refine ⟨fun t => UnitExponent.nu E t, fun t => GlobalTheory.Mem.Chr.CharModel.absChar_isAbsPow (F := E) t, ?_⟩
  intro m π hm
  induction π using Quotient.inductionOn with
  | _ π₁ =>
  obtain ⟨ω, hω⟩ := Central.exists_hasCentral E m π₁
  obtain ⟨c, hc⟩ := log_norm_zc ω
  have hn : (0 : ℝ) < 2 * Fintype.card (InfinitePlace E) := by
    have : Nonempty (InfinitePlace E) := inferInstance
    have := Fintype.card_pos (α := InfinitePlace E)
    positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set r : ℝ := -c / ((2 * Fintype.card (InfinitePlace E) : ℝ) * m) with hr
  set χ : HChar E := UnitExponent.nu E r with hχ
  set π₀ : CuspSub E m := π₁.twist χ with hπ₀
  have hω₀ : π₀.HasCentral (ω * χ ^ m) := hω.twist χ

  have hz : ∀ t, ‖(((ω * χ ^ m).1 (zc E t) : ℂˣ) : ℂ)‖ = 1 := fun t => by
    have e : (((ω * χ ^ m).1 (zc E t) : ℂˣ) : ℂ) = ((ω.1 (zc E t) : ℂˣ) : ℂ) * (((χ.1 (zc E t) : ℂˣ) : ℂ)) ^ m := by
      rw [Subgroup.coe_mul, Subgroup.coe_pow, MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul,
        Units.val_pow_eq_pow_val]
    rw [e, norm_mul, norm_pow, hc, hχ, norm_absChar_zc, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [Real.exp_eq_one_iff]
    rw [hr]
    field_simp
    ring

  have hu : π₀.IsUnitary := by
    obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π₀.ne_bot
    obtain ⟨C, hC⟩ := GlobalTheory.CompanionTheory.CuspFinGL.cuspFormsBoundedGL E m φ (π₀.cusp φ hφ) fun t g => by
      rw [CuspidalL2GL.splitCentre_eq_scalar, hω₀.apply hφ, norm_mul]
      have : (infId E (expU fun _ : InfinitePlace E => (t : ℂ))) = zc E t := rfl
      rw [this, hz t, one_mul]
    obtain ⟨g, hg⟩ : ∃ g, φ.1 g ≠ 0 := Function.ne_iff.1 fun e => h0 (Subtype.ext e)
    have hle : ∀ x, ‖(((ω * χ ^ m).1 x : ℂˣ) : ℂ)‖ ≤ 1 := fun x => by
      by_contra hcon
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖φ.1 g‖) (not_le.1 hcon)
      have := hC (GeneralLinearGroup.scalar (Fin m) (x ^ n) * g)
      rw [hω₀.apply hφ, norm_mul, map_pow, Units.val_pow_eq_pow_val, norm_pow] at this
      exact hn.not_ge ((le_div_iff₀ (norm_pos_iff.2 hg)).2 this)
    refine ⟨ω * χ ^ m, fun x => le_antisymm (hle x) ?_, hω₀⟩
    have := hle x⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at this
    exact (inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))).1 this
  refine ⟨CG.mk π₀, -r, (CG.isUnitary_mk π₀).2 hu, ?_⟩
  have hinv : χ * UnitExponent.nu E (-r) = 1 := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    apply Units.ext
    change Complex.exp ((r : ℂ) * GlobalTheory.Mem.Chr.CharModel.logNorm E x) *
      Complex.exp (((-r : ℝ) : ℂ) * GlobalTheory.Mem.Chr.CharModel.logNorm E x) = 1
    rw [← Complex.exp_add]
    push_cast
    ring_nf
    exact Complex.exp_zero
  show CG.mk π₁ = (CG.mk (π₁.twist χ)).twist (UnitExponent.nu E (-r))
  rw [show CG.mk (π₁.twist χ) = (CG.mk π₁).twist χ from rfl, ← CG.twist_mul, hinv, CG.twist_one]
end PositivityTheory.RgJS
