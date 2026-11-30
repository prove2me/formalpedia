-- Prove2me | solution 1 for GlobalTheory.DetShiftWeyl.mem_weyl_shift_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:21:03.986714+00:00
-- url     : https://prove2.me/submissions/a5486666-71e2-452c-a6d4-a16dafa0fb9c

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff
import Theorems.hex_5a.hex_7b.Thm_GlobalTheory_DetShiftWeyl_weyl_shift_le
import Theorems.hex_df.hex_9c.Thm_GlobalTheory_DetShiftWeyl_fullMinor_pow_mul_mem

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
theorem _root_.solution (N : ℕ) (μ : Fin N → ℕ) (c : ℕ) (f : MvPolynomial (Fin N × Fin N) ℤ) :
    f ∈ weyl ℤ N N le_rfl (fun s => μ s + c) ↔
      ∃ g ∈ weyl ℤ N N le_rfl μ, f = lpMinor ℤ (r := N) (n := N) N le_rfl le_rfl ^ c * g := by
  cases N with
  | zero =>
    have hμ : (fun s : Fin 0 => μ s + c) = μ := funext fun s => s.elim0
    rw [hμ]
    have h1 : lpMinor ℤ (r := 0) (n := 0) 0 le_rfl le_rfl = 1 := by unfold lpMinor; simp
    simp [h1]
  | succ m =>
    constructor
    · intro hf
      obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.mp (weyl_shift_le ℤ μ c hf)
      exact ⟨g, hg, hgf.symm⟩
    · rintro ⟨g, hg, rfl⟩
      exact fullMinor_pow_mul_mem ℤ μ c g hg
end GlobalTheory.DetShiftWeyl
