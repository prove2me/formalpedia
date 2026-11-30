-- Prove2me | solution 1 for Komlos.exists_nearInvariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:17:35.733582+00:00
-- url     : https://prove2.me/submissions/0b441f16-5fc2-4216-8044-ff84d8599e60

module
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
public import Definitions.hex_3c.hex_27.Def_Komlos_NearInvariant
public import Theorems.hex_57.hex_b0.Thm_Komlos_gridEmb_apply
public import Theorems.hex_29.hex_44.Thm_Komlos_gridEmb_injective
public import Theorems.hex_ab.hex_5f.Thm_Komlos_cubeP_neg
public import Theorems.hex_ce.hex_98.Thm_Komlos_sum_smul_eq_zero_of_neg
public import Theorems.hex_7d.hex_ac.Thm_Komlos_cast_gridM
public import Theorems.hex_66.hex_62.Thm_Komlos_cubeP_apply
public import Theorems.hex_a3.hex_2a.Thm_Komlos_cubeP_isDist
public import Theorems.hex_75.hex_b2.Thm_Komlos_mean_push
public import Theorems.hex_e5.hex_17.Thm_Komlos_push_apply
public import Theorems.hex_99.hex_00.Thm_Komlos_shiftDist_cubeP_sq_le
public import Theorems.hex_04.hex_20.Thm_Komlos_shiftDist_push
public import Theorems.hex_3f.hex_d9.Thm_Komlos_support_cubeP_subset
public import Theorems.hex_56.hex_07.Thm_Komlos_support_gridF_subset
public import Theorems.hex_78.hex_ec.Thm_Komlos_support_push
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.cubeP_apply
attribute [local simp] Komlos.push_apply
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero
attribute [local simp] Komlos.tr_zero


attribute [local simp] Komlos.gridEmb_apply
attribute [local simp] Komlos.cubeP_neg

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp
namespace Komlos
theorem _root_.solution {d N : ℕ} (hN : 0 < N) :
    ∃ P : (Fin d → ℝ) →₀ ℝ, IsDist P ∧ mean P = 0 ∧ (∀ x ∈ P.support, ‖x‖ ≤ 6) ∧
      ∀ g : Fin d → ℤ, (∑ k, ((g k : ℝ) / N) ^ 2) ≤ 1 →
        shiftDist P (gridEmb d N g) ≤ 3⁻¹ := by
  refine ⟨push (gridEmb d N) (gridEmb_injective hN) (cubeP d N), (cubeP_isDist hN).push, ?_, ?_,
    ?_⟩
  · rw [mean_push]
    exact sum_smul_eq_zero_of_neg _ (cubeP_neg d N)
  · intro x hx
    rw [support_push, mem_map] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 ?_
    intro k
    rw [Function.Embedding.coeFn_mk, gridEmb_apply, Real.norm_eq_abs, abs_div, Nat.abs_cast,
      div_le_iff₀ (by positivity), abs_le, ← cast_gridM]
    exact_mod_cast mem_Icc.1
      (Fintype.mem_piFinset.1 (support_cubeP_subset (support_gridF_subset N) hg) k)
  · intro g hg
    refine (shiftDist_push (e := gridEmb d N) g (cubeP d N)).trans_le ?_
    apply le_of_sq_le_sq _ (by norm_num)
    apply (shiftDist_cubeP_sq_le hN g).trans
    apply (div_le_div_of_nonneg_right hg (by norm_num)).trans (by norm_num)
end Komlos
