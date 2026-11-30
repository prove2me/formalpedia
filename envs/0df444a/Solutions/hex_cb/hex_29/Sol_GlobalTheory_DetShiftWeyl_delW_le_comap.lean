-- Prove2me | solution 1 for GlobalTheory.DetShiftWeyl.delW_le_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:37:39.608128+00:00
-- url     : https://prove2.me/submissions/b817a55a-52d9-403c-b500-1156b38554cf

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff
import Theorems.hex_fc.hex_54.Thm_GlobalTheory_DetShiftWeyl_mem_weyl_shift_iff
import Theorems.hex_cd.hex_a1.Thm_GlobalTheory_DetShiftWeyl_eval_fullMinor
import Theorems.hex_c1.hex_30.Thm_GlobalTheory_DetShiftWeyl_detMul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetShiftWeyl
open MvPolynomial WeylLatticeDuality GlobalTheory.IntegralityCompare
namespace GlobalTheory.DetShiftWeyl
theorem _root_.solution (p : ℕ) [Fact p.Prime] (T : Type) [Fintype T] (N : ℕ) (ν : T → Fin N → ℕ) (k : T → ℕ) :
    DelW p T N ν ≤ (DelW p T N (fun τ r => ν τ r + k τ)).comap (detMul ℂ_[p] N k) := by
  unfold DelW
  rw [AddSubgroup.closure_le]
  rintro F ⟨r, f, hr, hf, rfl⟩
  apply AddSubgroup.subset_closure
  refine ⟨r, fun τ => lpMinor ℤ (r := N) (n := N) N le_rfl le_rfl ^ k τ * f τ, hr,
    fun τ => (mem_weyl_shift_iff N (ν τ) (k τ) _).2 ⟨f τ, hf τ, rfl⟩, ?_⟩
  funext y
  simp only [detMul_apply, map_mul, map_pow, eval_fullMinor,
    Finset.prod_mul_distrib]
  ring
end GlobalTheory.DetShiftWeyl
