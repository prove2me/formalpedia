-- Prove2me | solution 1 for LateralTheory.E.GenPf.field_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:34:12.019264+00:00
-- url     : https://prove2.me/submissions/c0de96cd-7029-44be-995d-7c6b5c27d690

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
import Theorems.hex_53.hex_c4.Thm_LateralTheory_E_GenPf_field_log
import Theorems.hex_f4.hex_14.Thm_LateralTheory_E_GenPf_field_pow
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf
namespace LateralTheory.E.GenPf
theorem _root_.solution {q : ℕ} (j : ℤ) {K : Type} [Field K] (ζ : Prim q K) (c : ULift.{1} (ZMod q))
    (h : Finsupp.single ζ c ∈ twRel q j K) : c = 0 := by
  choose lg hlg hu using fun ξ => field_log ζ ξ
  let φ : (Prim q K →₀ ULift.{1} (ZMod q)) →ₗ[ULift.{1} (ZMod q)] ULift.{1} (ZMod q) :=
    Finsupp.linearCombination _ (fun ξ => ULift.up ((lg ξ ^ j : (ZMod q)ˣ) : ZMod q))
  have hk : twRel q j K ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨η, ξ, a, hξ, rfl⟩
    have e : lg η * a = lg ξ := hu ξ _ (by
      show ξ.1 = ζ.1 ^ ((lg η * a : (ZMod q)ˣ) : ZMod q).val
      rw [Units.val_mul, field_pow, ← hlg η, hξ])
    show φ _ = 0
    rw [map_sub]
    simp only [φ, Finsupp.linearCombination_single, ← e, one_smul, smul_eq_mul]
    rw [sub_eq_zero, mul_zpow]
    apply ULift.ext
    simp only [ULift.mul_down, Units.val_mul, ULift.one_down]
    ring
  have h1 : lg ζ = 1 := by
    haveI : NeZero (q : K) := ⟨ζ.2.1.ne_zero⟩
    haveI : NeZero q := NeZero.of_neZero_natCast K
    have e : lg ζ * lg ζ = lg ζ := hu ζ _ (by
      show ζ.1 = ζ.1 ^ ((lg ζ * lg ζ : (ZMod q)ˣ) : ZMod q).val
      rw [Units.val_mul, field_pow, ← hlg ζ, ← hlg ζ])
    simpa using e
  have := hk h
  simp only [LinearMap.mem_ker, φ, Finsupp.linearCombination_single, h1, one_zpow, smul_eq_mul] at this
  exact (mul_one c).symm.trans this
end LateralTheory.E.GenPf
