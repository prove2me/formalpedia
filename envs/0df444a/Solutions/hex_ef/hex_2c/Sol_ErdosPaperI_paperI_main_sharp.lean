-- Prove2me | solution 1 for ErdosPaperI.paperI_main_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:04:09.970359+00:00
-- url     : https://prove2.me/submissions/d0d0d991-c9f6-4fa7-a848-694d7b29aa60

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
public import Theorems.hex_e5.hex_a0.Thm_ErdosPaperI_Split_toLib_n
public import Theorems.hex_06.hex_81.Thm_ErdosPaperI_Split_toLib_Phi
public import Theorems.hex_30.hex_8c.Thm_PaperI_Split_paperI_main_sharp


set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
namespace ErdosPaperI
theorem _root_.solution (G : Split) : G.Phi ≤ (G.n : ℝ) ^ 2 / 6 + (G.n : ℝ) / 2 := by
  rw [← G.toLib_Phi, ← G.toLib_n]
  exact PaperI.Split.paperI_main_sharp G.toLib
end ErdosPaperI
