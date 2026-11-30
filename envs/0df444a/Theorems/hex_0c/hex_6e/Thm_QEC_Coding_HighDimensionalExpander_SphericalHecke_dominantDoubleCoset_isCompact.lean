-- Prove2me | Theorems.hex_0c.hex_6e.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_dominantDoubleCoset_isCompact
-- name    : QEC.Coding.HighDimensionalExpander.SphericalHecke.dominantDoubleCoset_isCompact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T10:48:12.602371+00:00
-- url     : https://prove2.me/theorems/0c6e511a-a673-4d65-967e-7aa5a6dc22ed
-- title:
--   Spherical Hecke: dominant Double Coset is Compact
-- statement:
--   The Spherical Hecke construction uses the dominant Double Coset is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/Hecke/CartanDecomposition.lean#L2110-L2114
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/Hecke/CartanDecomposition.lean#L2110-L2114

import Definitions.hex_5e.hex_5f.Def_QEC_Coding_HighDimensionalExpander_Hecke_SphericalHecke
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Definitions.hex_c4.hex_2f.Def_QEC_Coding_HighDimensionalExpander_Hecke_CartanDecomposition
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open scoped LocalTopology MatrixGroups Pointwise Valued
open Module
universe u

theorem QEC.Coding.HighDimensionalExpander.SphericalHecke.dominantDoubleCoset_isCompact
    (k : Type u) [Field k] [Finite k] {d : ℕ}
    (weight : DominantCoweight d) : IsCompact (dominantDoubleCoset k weight) := by sorry
