-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.TrOld.rep_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:20:52.448485+00:00
-- url     : https://prove2.me/submissions/c50e735c-4db5-48dc-8d46-a177c5396060

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_5c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusOldformTraceToGammaZero
import Theorems.hex_74.hex_5f.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_mulInv_10
import Theorems.hex_84.hex_7c.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_mem_iff
import Theorems.hex_bd.hex_01.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_rep_none_10
import Theorems.hex_38.hex_74.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_rep_none_11
import Theorems.hex_16.hex_98.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_rep_some_10
import Theorems.hex_02.hex_e4.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_rep_some_11
import Theorems.hex_0f.hex_ed.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_cop
import Theorems.hex_78.hex_a4.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_not_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.TrOld
variable {N l : ℕ} {a b : ℤ} {h : (l : ℤ) * b - N * a = 1}
namespace GlobalTheory.HeckeFamilyMatrices.TrOld
theorem _root_.solution (hN : 0 < N) (hl : l.Prime) (o₁ o₂ : Option (Fin l))
    (hm : rep N l a b h o₁ * (rep N l a b h o₂)⁻¹ ∈ Gamma0 (N * l)) : o₁ = o₂ := by
  have hc : IsCoprime (N : ℤ) l := cop (h := h)
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  rw [mem_iff, mulInv_10] at hm
  push_cast at hm
  rcases o₁ with _ | i <;> rcases o₂ with _ | j
  · rfl
  · exfalso
    rw [rep_none_10, rep_none_11, rep_some_10] at hm
    exact not_dvd hN hl (by simpa using hm)
  · exfalso
    rw [rep_some_10, rep_none_11, rep_none_10] at hm
    exact not_dvd hN hl (by simpa using hm)
  · rw [rep_some_10, rep_some_11, rep_some_10, rep_some_11] at hm
    have e : (N : ℤ) * (N * (j : ℕ) + l * b) - (N * (i : ℕ) + l * b) * N =
        N * (N * (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))) := by ring
    rw [e] at hm
    have h1 : (l : ℤ) ∣ N * (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) := (mul_dvd_mul_iff_left hN'.ne').1 hm
    have h2 : (l : ℤ) ∣ ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) := hc.symm.dvd_of_dvd_mul_left h1
    have h3 : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h2
      have := i.isLt
      have := j.isLt
      rw [abs_lt]
      constructor <;> omega
    congr 1
    ext
    omega
end GlobalTheory.HeckeFamilyMatrices.TrOld
