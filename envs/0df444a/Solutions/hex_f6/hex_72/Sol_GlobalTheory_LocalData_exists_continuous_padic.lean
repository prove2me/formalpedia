-- Prove2me | solution 1 for GlobalTheory.LocalData.exists_continuous_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:52:39.40245+00:00
-- url     : https://prove2.me/submissions/3c00614c-6a5c-4a89-9c2d-6f5d21b255e4

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Theorems.hex_0f.hex_ec.Thm_GlobalTheory_LocalData_norm_ratCast_le_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S.Loc NumberField IsDedekindDomain ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalData
variable {K : Type*} [NormedField K] [IsUltrametricDist K] (l : ℕ) [hl : Fact l.Prime]
namespace GlobalTheory.LocalData
theorem _root_.solution [CharZero K] [CompleteSpace K] (h : ‖(l : K)‖ < 1) :
    ∃ j : ℚ_[l] →+* K, Continuous j := by
  let w : AbsoluteValue ℚ ℝ := Rat.AbsoluteValue.padic l
  let i : WithAbs w →+* ℚ_[l] := (Rat.castHom ℚ_[l]).comp (WithAbs.equiv w).toRingHom
  let f : WithAbs w →+* K := (Rat.castHom K).comp (WithAbs.equiv w).toRingHom
  have hi : ∀ x, ‖i x‖ = ‖x‖ := fun x => Padic.eq_padicNorm _
  have hi' : Isometry i := AddMonoidHomClass.isometry_of_norm i hi
  have hf : UniformContinuous f := by
    refine uniformContinuous_of_continuousAt_zero f ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h
    have hl0 : (l : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hl.out.ne_zero)
    have hl1 : (0 : ℝ) < ‖(((l : ℚ) ^ n : ℚ) : ℚ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast hl0)
    refine ⟨_, hl1, fun {x} hx => ?_⟩
    rw [dist_zero_right, ← hi] at hx
    rw [map_zero, dist_zero_right]
    set q : ℚ := WithAbs.equiv w x
    change ‖(q : ℚ_[l])‖ < _ at hx
    change ‖(q : K)‖ < ε
    have h1 : ‖((q / (l : ℚ) ^ n : ℚ) : K)‖ ≤ 1 := by
      refine norm_ratCast_le_one l h ?_
      rw [Rat.cast_div, norm_div, div_le_one hl1]
      exact hx.le
    have h2 : (q : K) = ((q / (l : ℚ) ^ n : ℚ) : K) * (l : K) ^ n := by
      have : q = q / (l : ℚ) ^ n * (l : ℚ) ^ n := (div_mul_cancel₀ q hl0).symm
      exact_mod_cast congrArg (Rat.cast : ℚ → K) this
    rw [h2, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) h1).trans_lt hn
  have hd : DenseRange i :=
    (Padic.denseRange_ratCast l).mono (by
      rintro _ ⟨q, rfl⟩
      exact ⟨WithAbs.toAbs w q, rfl⟩)
  exact ⟨IsDenseInducing.extendRingHom hi'.isUniformInducing hd hf,
    (uniformContinuous_uniformly_extend hi'.isUniformInducing hd hf).continuous⟩
end GlobalTheory.LocalData
