-- Prove2me | solution 1 for Komlos.sum_smul_eq_zero_of_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:56:44.39803+00:00
-- url     : https://prove2.me/submissions/38f2ad0f-6f9e-4358-9d66-ce4105f0e6af

module
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
public import Definitions.hex_3c.hex_27.Def_Komlos_NearInvariant
public import Theorems.hex_57.hex_b0.Thm_Komlos_gridEmb_apply
public import Theorems.hex_fd.hex_9c.Thm_Komlos_gridF_neg
public import Theorems.hex_ab.hex_5f.Thm_Komlos_cubeP_neg
public import Theorems.hex_66.hex_62.Thm_Komlos_cubeP_apply
public import Theorems.hex_e5.hex_17.Thm_Komlos_push_apply
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.cubeP_apply
attribute [local simp] Komlos.push_apply
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero
attribute [local simp] Komlos.tr_zero


attribute [local simp] Komlos.gridEmb_apply
attribute [local simp] Komlos.gridF_neg
attribute [local simp] Komlos.cubeP_neg

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp
namespace Komlos
theorem _root_.solution {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ F]
    (f : E →+ F) {P : E →₀ ℝ} (hP : ∀ x, P (-x) = P x) : (P.sum fun x r ↦ r • f x) = 0 := by
  have hP' : equivMapDomain (Equiv.neg E) P = P := by
    ext x
    simp only [equivMapDomain_apply, Equiv.neg_symm, Equiv.neg_apply, hP]
  apply (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
  rw [two_smul, ← eq_neg_iff_add_eq_zero]
  simpa only [hP', Equiv.neg_apply, map_neg, smul_neg, Finsupp.sum_neg] using
    Finsupp.sum_equivMapDomain (Equiv.neg E) P (fun x r ↦ r • f x)
end Komlos
