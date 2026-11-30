-- Prove2me | solution 1 for FiniteLPDuality.farkas_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:00:51.066133+00:00
-- url     : https://prove2.me/submissions/88391556-7a0e-41ad-a156-4e3de1972245

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
public import Theorems.hex_3f.hex_70.Thm_ErdosPaperI_FiniteLP_farkas_ge


set_option autoImplicit true
@[expose] public section
public section
open FiniteLPDuality
namespace FiniteLPDuality
theorem _root_.solution {ι κ : Type*} [Fintype ι] [Fintype κ] (N : ι → κ → ℝ) (c : ι → ℝ)
    (hinfeas : ¬ ∃ x : κ → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ i, c i ≤ ∑ j, N i j * x j)) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, N i j * y i ≤ 0) ∧ 0 < ∑ i, c i * y i :=
  FiniteLP.farkas_ge N c hinfeas
end FiniteLPDuality
