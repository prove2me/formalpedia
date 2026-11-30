-- Prove2me | Theorems.hex_00.hex_71.Thm_SYK_normalizedHamiltonian_smul
-- name    : SYK.normalizedHamiltonian_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:58:50.866674+00:00
-- url     : https://prove2.me/theorems/00713add-5635-5bb6-977f-571c472d408e
-- title:
--   SYK: normalized Hamiltonian smul
-- statement:
--   The standard Hamiltonian commutes with real scalar multiplication.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/GaussianDisorder.lean#L112-L117
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/GaussianDisorder.lean#L112-L117

module
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open MeasureTheory
open ProbabilityTheory
open SYK

theorem SYK.normalizedHamiltonian_smul
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (s : ℝ) (g : CouplingSpace P.N P.q) :
    normalizedHamiltonian P M (s • g) = s • normalizedHamiltonian P M g := by sorry
