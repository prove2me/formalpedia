-- Prove2me | solution 1 for GlobalTheory.AlgebraicIntegerMultiple.exists_int_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:52:31.848035+00:00
-- url     : https://prove2.me/submissions/5e86ca4d-9dc7-40b9-88d2-5b72c91bf23f

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicInt
import Theorems.hex_2a.hex_dc.Thm_GlobalTheory_AlgebraicIntegerMultiple_isAlgebraic_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlgebraicIntegerMultiple
open NumberField
namespace GlobalTheory.AlgebraicIntegerMultiple
theorem _root_.solution {E : Type} [Field E] [NumberField E] {d : ℕ}
    {L : Submodule (RingOfIntegers E) (Fin d → E)}
    (hL : Submodule.IsLattice E L) (w : Fin d → E) :
    ∃ N : ℤ, N ≠ 0 ∧ N • w ∈ L := by
  have hw : w ∈ Submodule.span E (L : Set (Fin d → E)) := by
    rw [hL.span_eq_top]; trivial
  induction hw using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have h1 : (a * b) • x = b • (a • x) := by rw [mul_comm, mul_smul]
    have h2 : (a * b) • y = a • (b • y) := mul_smul a b y
    rw [smul_add, h1, h2]
    exact L.add_mem (zsmul_mem hax b) (zsmul_mem hby a)
  | smul c x _ hx =>
    obtain ⟨N, hN, hNx⟩ := hx
    obtain ⟨y, hy, hint⟩ := (isAlgebraic_int c).exists_integral_multiple
    let a : RingOfIntegers E := ⟨y • c, hint⟩
    refine ⟨y * N, mul_ne_zero hy hN, ?_⟩
    have key : (y * N) • (c • x) = a • (N • x) := by
      rw [← algebraMap_smul E a (N • x)]
      ext i
      simp [a, Pi.smul_apply, zsmul_eq_mul]
      ring
    rw [key]
    exact L.smul_mem a hNx
end GlobalTheory.AlgebraicIntegerMultiple
