-- Prove2me | solution 1 for GlobalTheory.DetShiftWeyl.rowDiv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:57:12.227237+00:00
-- url     : https://prove2.me/submissions/857ff1ad-3b5b-4c92-9c62-8d8d6670e1aa

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff
import Theorems.hex_00.hex_3b.Thm_P2M_GlobalTheory_DetShiftWeyl_rowDiv_add__52bc765ed080
import Theorems.hex_57.hex_4e.Thm_P2M_GlobalTheory_DetShiftWeyl_rowDiv_smul__da60145accdd
import Theorems.hex_74.hex_7a.Thm_P2M_GlobalTheory_DetShiftWeyl_rowDiv_zero__450f2b70b065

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
theorem _root_.solution (R : Type) [CommRing R] {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) (a b : Fin r) (k : ℕ)
    (f : MvPolynomial (Fin r × Fin n) R) (hf : f ∈ weyl R r n hn ν) : rowDiv R a b k f ∈ weyl R r n hn ν := by
  unfold weyl at hf ⊢
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact Submodule.subset_span ⟨(a, b, k) :: w, rfl⟩
  | zero => rw [rowDiv_zero']; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [rowDiv_add']; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [rowDiv_smul']; exact Submodule.smul_mem _ t hx
end GlobalTheory.DetShiftWeyl
