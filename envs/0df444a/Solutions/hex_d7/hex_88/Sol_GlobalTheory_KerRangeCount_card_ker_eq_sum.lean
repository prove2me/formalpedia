-- Prove2me | solution 1 for GlobalTheory.KerRangeCount.card_ker_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:05:30.756679+00:00
-- url     : https://prove2.me/submissions/da00456a-2060-4aa9-a474-57cd4e2d9c48

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_49.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CardSubspacesOfFinrankMulCardBases
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Theorems.hex_5b.hex_25.Thm_GlobalTheory_KerRangeCount_gaussBin_add
import Theorems.hex_5e.hex_34.Thm_GlobalTheory_KerRangeCount_gaussBin_symm
import Theorems.hex_a1.hex_d3.Thm_GlobalTheory_KerRangeCount_card_below
import Theorems.hex_6c.hex_00.Thm_GlobalTheory_KerRangeCount_card_above
import Theorems.hex_38.hex_10.Thm_GlobalTheory_KerRangeCount_card_above_eq_zero
import Theorems.hex_91.hex_93.Thm_Formalism_L2_Col_gaussBin_eq_zero
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory GlobalTheory.KerRangeCount
namespace GlobalTheory.KerRangeCount
theorem _root_.solution (k U U' : Type) [Field k] [Fintype k] [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] [AddCommGroup U'] [Module k U'] [FiniteDimensional k U'] (n t d : ℕ)
    (f : U →ₗ[k] U') (hU : Module.finrank k U = n + t) (hU' : Module.finrank k U' = n) :
    Nat.card {W : Submodule k U // Module.finrank k W + d = n + t ∧ W ≤ LinearMap.ker f} =
      ∑ j ∈ Finset.range (d + 1), Fintype.card k ^ ((n - j) * (d - j)) *
        gaussBin (Fintype.card k) t (d - j) *
        Nat.card {W' : Submodule k U' // Module.finrank k W' = j ∧ LinearMap.range f ≤ W'} := by
  have hrk := f.finrank_range_add_finrank_ker
  have hle := (LinearMap.range f).finrank_le
  by_cases hd : d < Module.finrank k (LinearMap.range f)
  · have : IsEmpty {W : Submodule k U // Module.finrank k W + d = n + t ∧ W ≤ LinearMap.ker f} :=
      ⟨fun W => by have := Submodule.finrank_mono W.2.2; have := W.2.1; omega⟩
    rw [Nat.card_of_isEmpty, Finset.sum_eq_zero]
    intro j hj
    rw [Finset.mem_range] at hj
    rw [card_above_eq_zero _ (by omega), mul_zero]
  obtain ⟨e, he⟩ : ∃ e, d = Module.finrank k (LinearMap.range f) + e := Nat.exists_eq_add_of_le (by omega)
  obtain ⟨m, hm⟩ : ∃ m, n = Module.finrank k (LinearMap.range f) + m := Nat.exists_eq_add_of_le (by omega)
  have hker : Module.finrank k (LinearMap.ker f) = t + m := by omega
  have hL : Nat.card {W : Submodule k U // Module.finrank k W + d = n + t ∧ W ≤ LinearMap.ker f} =
      gaussBin (Fintype.card k) (t + m) e := by
    by_cases hem : e ≤ t + m
    · rw [← gaussBin_symm Fintype.card_ne_zero (t + m) (t + m - e) e (by omega), ← hker, ← card_below]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun W => and_congr_left fun _ => by omega)
    · have : IsEmpty {W : Submodule k U // Module.finrank k W + d = n + t ∧ W ≤ LinearMap.ker f} :=
        ⟨fun W => by have := W.2.1; omega⟩
      rw [Nat.card_of_isEmpty, gaussBin_eq_zero _ (by omega)]
  rw [hL, gaussBin_add Fintype.card_ne_zero, show d + 1 = Module.finrank k (LinearMap.range f) + (e + 1) by omega,
    Finset.sum_range_add _ (Module.finrank k (LinearMap.range f)), Finset.sum_eq_zero (s := Finset.range (Module.finrank k (LinearMap.range f))),
    zero_add]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [card_above, hU', show n - Module.finrank k (LinearMap.range f) = m by omega,
      show n - (Module.finrank k (LinearMap.range f) + l) = m - l by omega,
      show d - (Module.finrank k (LinearMap.range f) + l) = e - l by omega, mul_comm (m - l)]
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [card_above_eq_zero _ hj, mul_zero]
end GlobalTheory.KerRangeCount
