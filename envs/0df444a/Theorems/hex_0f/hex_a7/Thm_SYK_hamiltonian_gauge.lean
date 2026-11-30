-- Prove2me | Theorems.hex_0f.hex_a7.Thm_SYK_hamiltonian_gauge
-- name    : SYK.hamiltonian_gauge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:34.002463+00:00
-- url     : https://prove2.me/theorems/0fa7d3a7-b26c-54a5-93c7-ae3fc2255e55
-- title:
--   SYK: hamiltonian gauge
-- statement:
--   Conjugation of the Hamiltonian by a gauge element.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/CliffordSignParity.lean#L369-L390
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/CliffordSignParity.lean#L369-L390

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

theorem SYK.hamiltonian_gauge {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (P : Params) (hN : Even P.N) (M : MajoranaSystem P.N A) (J : InteractionIndex P.N P.q → ℝ)
    (s : Fin P.N → ℝ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    ∃ U V : A, U * V = 1 ∧ V * U = 1 ∧
      hamiltonian P M (fun I => signCharacter s I * J I) = U * hamiltonian P M J * V := by sorry
