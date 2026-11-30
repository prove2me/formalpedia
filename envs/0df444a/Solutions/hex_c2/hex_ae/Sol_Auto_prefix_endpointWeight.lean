-- Prove2me | solution 1 for Auto.prefix_endpointWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:06:45.883276+00:00
-- url     : https://prove2.me/submissions/9c46590b-b845-4033-a998-fcc8d5d6c004

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_5f.hex_f3.Thm_Auto_prefixWeight_succ
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution : ∀ m k : ℕ, ∀ hk : k ≤ m, k < m →
    prefixWeight m k hk = 2 ^ m - 2 ^ (m - k)
  | 0, k, hk, hlt => by omega
  | 1, k, hk, hlt => by
    have hk0 : k = 0 := by omega
    subst k
    simp [prefixWeight]
  | m + 2, k, hk, hlt => by
    by_cases hk0 : k = 0
    · subst k
      simp [prefixWeight]
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [prefixWeight_succ]
      rw [solution (m + 1) l (by omega) (by omega)]
      have hsub : m + 2 - (l + 1) = m + 1 - l := by omega
      rw [hsub]
      have hpow : 2 ^ (m + 1 - l) ≤ 2 ^ (m + 1) := by
        apply Nat.pow_le_pow_right (by omega)
        omega
      calc
        2 ^ (m + 1) + (2 ^ (m + 1) - 2 ^ (m + 1 - l)) =
            (2 ^ (m + 1) + 2 ^ (m + 1)) - 2 ^ (m + 1 - l) :=
          (Nat.add_sub_assoc hpow _).symm
        _ = 2 ^ (m + 2) - 2 ^ (m + 1 - l) := by
          congr 1
          rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
          omega
end Auto
