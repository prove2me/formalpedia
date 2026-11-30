-- Prove2me | solution 1 for N4Code.universalEqual_of_alpha_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:02:46.971532+00:00
-- url     : https://prove2.me/submissions/7491463e-2230-4305-8bae-9949e318a9e0

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_0a.hex_d3.Thm_N4Code_alpha_eq_card
import Theorems.hex_1d.hex_02.Thm_N4Code_dCode_le


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {C D : Code n}
    (h : ∀ d ∈ Finset.Icc 0 n, alpha C d = alpha D d) :
    UniversalEqual C D := by
  intro ε hε0 hε1
  unfold lambda
  congr 1
  have hC := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Word n)))
      (t := Finset.Icc 0 n) (g := fun y => dCode C y)
      (f := fun y => (1 - ε) ^ (n - dCode C y) * ε ^ (dCode C y))
      (by intro y hy; rw [Finset.mem_Icc]; exact ⟨Nat.zero_le _, dCode_le C y⟩)
  have hD := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Word n)))
      (t := Finset.Icc 0 n) (g := fun y => dCode D y)
      (f := fun y => (1 - ε) ^ (n - dCode D y) * ε ^ (dCode D y))
      (by intro y hy; rw [Finset.mem_Icc]; exact ⟨Nat.zero_le _, dCode_le D y⟩)
  rw [← hC, ← hD]
  apply Finset.sum_congr rfl
  intro d hd
  have hsumC : (∑ y ∈ (Finset.univ : Finset (Word n)).filter (fun y => dCode C y = d),
      (1 - ε) ^ (n - d) * ε ^ d) = alpha C d * ((1 - ε) ^ (n - d) * ε ^ d) := by
    rw [alpha_eq_card C d]
    rw [Finset.sum_const]
    simp [nsmul_eq_mul]
  have hsumD : (∑ y ∈ (Finset.univ : Finset (Word n)).filter (fun y => dCode D y = d),
      (1 - ε) ^ (n - d) * ε ^ d) = alpha D d * ((1 - ε) ^ (n - d) * ε ^ d) := by
    rw [alpha_eq_card D d]
    rw [Finset.sum_const]
    simp [nsmul_eq_mul]
  calc
    (∑ i with dCode C i = d, (1 - ε) ^ (n - dCode C i) * ε ^ (dCode C i))
        = alpha C d * ((1 - ε) ^ (n - d) * ε ^ d) := by
            trans (∑ y ∈ (Finset.univ : Finset (Word n)).filter (fun y => dCode C y = d),
                (1 - ε) ^ (n - d) * ε ^ d)
            · apply Finset.sum_congr rfl
              intro y hy
              rw [Finset.mem_filter] at hy
              rw [hy.2]
            · exact hsumC
    _ = alpha D d * ((1 - ε) ^ (n - d) * ε ^ d) := by
            rw [h d hd]
    _ = ∑ i with dCode D i = d, (1 - ε) ^ (n - dCode D i) * ε ^ (dCode D i) := by
            trans (∑ y ∈ (Finset.univ : Finset (Word n)).filter (fun y => dCode D y = d),
                (1 - ε) ^ (n - d) * ε ^ d)
            · exact hsumD.symm
            · apply Finset.sum_congr rfl
              intro y hy
              rw [Finset.mem_filter] at hy
              rw [hy.2]
end N4Code
