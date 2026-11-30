-- Prove2me | solution 1 for Nikodym.Scaffold.digitMap_injOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:11:43.005559+00:00
-- url     : https://prove2.me/submissions/be4a3313-b435-4bc2-9c72-4a326d92d9b2

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Theorems.hex_06.hex_34.Thm_Nikodym_Scaffold_D_zero
import Theorems.hex_cd.hex_fc.Thm_Nikodym_Scaffold_D_cons_zero
import Theorems.hex_03.hex_3d.Thm_Nikodym_Scaffold_D_cons_succ
import Theorems.hex_6f.hex_54.Thm_Nikodym_Scaffold_digits_eq_zero
import Theorems.hex_93.hex_d9.Thm_Nikodym_Scaffold_box_sub
import Theorems.hex_61.hex_5b.Thm_Nikodym_Scaffold_coe_boxFinset
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
attribute [local simp] Nikodym.Scaffold.coe_boxFinset
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.mem_boxFinset
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff


attribute [local simp] Nikodym.Scaffold.D_zero
attribute [local simp] Nikodym.Scaffold.D_cons_zero
attribute [local simp] Nikodym.Scaffold.D_cons_succ

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (h : Scaffold b σ φ K₀ K₁) {ρ : ℝ}
    (hρ : 2 * ρ * Real.sqrt (Fintype.card ι) < 1) {k : ℕ} (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) :
    Set.InjOn (fun w : Fin k → R ↦ ∑ i, (D Q i : R) * w i)
      {w | ∀ i, w i ∈ box σ (ρ * Q i)} := by
  intro w hw w' hw' heq
  have hβ : ∀ i, w i - w' i ∈ box σ (2 * ρ * Q i) := fun i ↦ by
    have := box_sub (hw i) (hw' i)
    rwa [show ρ * Q i + ρ * Q i = 2 * ρ * Q i by ring] at this
  have hsum : ∑ i, (D Q i : R) * (w i - w' i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr heq
  have := h.digits_eq_zero hρ Q hQ (w - w') hβ hsum
  exact sub_eq_zero.mp this
end Nikodym.Scaffold
