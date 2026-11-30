-- Prove2me | Theorems.hex_03.hex_8d.Thm_GlobalTheory_RowTie_EigTwist_roots_charpoly_smul_matrix
-- name    : GlobalTheory.RowTie.EigTwist.roots_charpoly_smul_matrix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:14:43.303571+00:00
-- url     : https://prove2.me/theorems/038d6682-fcf2-5261-9de4-4f9b79c2597d
-- title:
--   Eig Twist: roots charpoly smul matrix
-- statement:
--   The Eig Twist construction uses the roots charpoly smul matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RootsCharpolySmulMatrix.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RootsCharpolySmulMatrix.lean#L13-L36

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne
open scoped TensorProduct
open GlobalTheory GlobalTheory.RowTie GlobalTheory.RowTie.EigTwist

theorem GlobalTheory.RowTie.EigTwist.roots_charpoly_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (u : ℂ) :
    (u • M).charpoly.roots = M.charpoly.roots.map (· * u) := by sorry
