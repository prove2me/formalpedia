-- Prove2me | Theorems.hex_03.hex_a7.Thm_SYK_MajoranaSystem_exists_gauge
-- name    : SYK.MajoranaSystem.exists_gauge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:29.428529+00:00
-- url     : https://prove2.me/theorems/03a796b9-af96-507f-b8bd-9906677e81e3
-- title:
--   Majorana System: exists gauge
-- statement:
--   For every set `S` of labels there is an invertible element conjugating
--   `ψ j` to `-ψ j` for `j ∈ S` and fixing `ψ j` otherwise.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/CliffordSignParity.lean#L83-L100
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/CliffordSignParity.lean#L83-L100

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK
open SYK.MajoranaSystem
variable {N : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)

theorem SYK.MajoranaSystem.exists_gauge (hN : Even N) (S : Finset (Fin N)) :
    ∃ U V : A, U * V = 1 ∧ V * U = 1 ∧
      ∀ j, U * M.ψ j = (if j ∈ S then (-1 : ℂ) else 1) • (M.ψ j * U) := by sorry
