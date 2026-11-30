-- Prove2me | solution 1 for P2M_PositivityTheory_RgUd_T_Nil_Asm_bez__164613038071
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:59:49.196069+00:00
-- url     : https://prove2.me/submissions/f60dc9fb-28b1-4567-89cd-8fea665a0fa8

import Mathlib
import Definitions.hex_57.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_AevalProdLinearFactors
import Theorems.hex_d7.hex_4a.Thm_PositivityTheory_RgUd_T_Nil_Asm_pow_mem
import Theorems.hex_2e.hex_b9.Thm_PositivityTheory_RgUd_T_Nil_Asm_aeval_mem
import Theorems.hex_40.hex_0a.Thm_PositivityTheory_RgUd_T_Nil_Asm_isCoprime_list_prod_left
import Theorems.hex_1c.hex_06.Thm_PositivityTheory_RgUd_T_Nil_Asm_isCoprime_list_prod_right
import Theorems.hex_9d.hex_bf.Thm_PositivityTheory_RgUd_T_Nil_Asm_isCoprime_lin
import Theorems.hex_a0.hex_e3.Thm_PositivityTheory_RgUd_T_Nil_Asm_aeval_prod_lin
import Theorems.hex_29.hex_86.Thm_PositivityTheory_RgUd_T_Nil_Asm_aeval_prod_linear_factors
import Theorems.hex_fb.hex_2f.Thm_PositivityTheory_RgUd_T_Nil_Asm_pow_mul_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Asm
namespace PositivityTheory.RgUd.T.Nil.Asm
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module ℂ M] (K : Submodule ℂ M) (R R' : M →ₗ[ℂ] M)
    (hRR : R ∘ₗ R' = LinearMap.id) (hR'R : R' ∘ₗ R = LinearMap.id) (hK : ∀ m ∈ K, R m ∈ K) (c : ℝ) (hc : 1 < c)
    (d : ℕ) (a : List ℝ) (ha : ∀ x ∈ a, 2 * x < d) (ζ : M)
    (h1 : ((a.map fun x => R - ((c ^ x : ℝ) : ℂ) • LinearMap.id).prod : Module.End ℂ M) ζ ∈ K)
    (h2 : ((a.map fun x => ((c ^ (d : ℝ) : ℝ) : ℂ) • R' - ((c ^ x : ℝ) : ℂ) • LinearMap.id).prod : Module.End ℂ M) ζ ∈ K) :
    ζ ∈ K := by
  set β : ℂ := ((c ^ (d : ℝ) : ℝ) : ℂ)
  set γ : ℝ → ℂ := fun x => ((c ^ x : ℝ) : ℂ)
  have hRR' : (R : Module.End ℂ M) * R' = 1 := hRR
  have hR'R' : (R' : Module.End ℂ M) * R = 1 := hR'R

  have hQ : ((a.map fun x => β • (1 : Module.End ℂ M) - γ x • R).prod : Module.End ℂ M) ζ ∈ K := by
    rw [← pow_mul_prod R R' hRR' hR'R' β γ a, Module.End.mul_apply]
    exact pow_mem K R hK _ _ h2

  have hc0 : 0 < c := by linarith
  have hcop : IsCoprime ((a.map fun x => X - C (γ x)).prod) ((a.map fun x => C β - C (γ x) * X).prod) := by
    refine isCoprime_list_prod_left _ _ a fun x hx => isCoprime_list_prod_right _ _ a fun y hy => ?_
    refine isCoprime_lin (γ x) β (γ y) ?_
    have hlt : c ^ y * c ^ x < c ^ (d : ℝ) := by
      rw [← Real.rpow_add hc0]
      exact Real.rpow_lt_rpow_of_exponent_lt hc (by linarith [ha x hx, ha y hy])
    intro h0
    have : (c ^ (d : ℝ) : ℝ) = c ^ y * c ^ x := by
      have h0' : β = γ y * γ x := sub_eq_zero.1 h0
      simp only [β, γ] at h0'
      exact_mod_cast h0'
    linarith
  obtain ⟨u, v, huv⟩ := hcop
  have key := congrArg (fun p => (aeval (R : Module.End ℂ M) p) ζ) huv
  simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply] at key
  rw [← key]
  refine K.add_mem (aeval_mem K R hK u _ ?_) (aeval_mem K R hK v _ ?_)
  · rw [aeval_prod_lin R γ a]; exact h1
  · rw [aeval_prod_linear_factors R β γ a]
    convert hQ using 3
    refine List.map_congr_left fun x _ => ?_
    rfl
end PositivityTheory.RgUd.T.Nil.Asm
