-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_ratio_S_b755ee7c6318
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:22.640591+00:00
-- url     : https://prove2.me/submissions/2eb124a9-1d47-4181-b497-38511f99c778

import Mathlib
import Definitions.hex_34.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioInvariant
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
import Theorems.hex_aa.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_discriminant_eq_of_coe_eq_f9d74e04a998
import Theorems.hex_c2.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_coe_S_smul_2e708bf276e1
import Theorems.hex_f3.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_discriminant_S_smul_0becc60807fd
import Theorems.hex_88.hex_12.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_divPoint_bd49d4201cd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm
open scoped MatrixGroups
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant
theorem _root_.solution (n : ℕ+) (τ : ℍ) (j b k : ℕ) (h : j * b + 1 = (n : ℕ) * k) :
    discriminant (divPoint n j (ModularGroup.S • τ)) / discriminant (ModularGroup.S • τ) =
      discriminant (divPoint n b τ) / discriminant τ := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hC : (j : ℂ) * b + 1 = (n : ℕ) * k := by exact_mod_cast h
  have hZ : (j : ℤ) * (-(b : ℤ)) - (-(k : ℤ)) * ((n : ℕ) : ℤ) = 1 := by
    have : ((j * b + 1 : ℕ) : ℤ) = (((n : ℕ) * k : ℕ) : ℤ) := by rw [h]
    push_cast at this
    linarith
  have hden : (((((n : ℕ) : ℤ)) : ℂ) * (divPoint n b τ : ℂ) + ((-(b : ℤ) : ℤ) : ℂ)) = τ := by
    rw [coe_divPoint]; push_cast; field_simp; ring
  have e := discriminant_eq_of_coe_eq (j : ℤ) (-(k : ℤ)) ((n : ℕ) : ℤ) (-(b : ℤ)) hZ
    (z := divPoint n b τ) (w := divPoint n j (ModularGroup.S • τ)) (by
      rw [hden, coe_divPoint, coe_divPoint, coe_S_smul]
      push_cast
      field_simp
      linear_combination (-1 : ℂ) * hC)
  rw [e, hden, discriminant_S_smul]
  have := discriminant_ne_zero τ
  field_simp
end GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant
