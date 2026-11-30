-- Prove2me | Theorems.hex_20.hex_c9.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_projectiveDominant_rankFour_secondCompound_inv_orderLowerBound
-- name    : QEC.Coding.HighDimensionalExpander.SphericalHecke.projectiveDominant_rankFour_secondCompound_inv_orderLowerBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T10:44:29.125362+00:00
-- url     : https://prove2.me/theorems/20c969b6-a13d-40fc-97fa-2347bea6d94d
-- title:
--   Spherical Hecke: projective Dominant rank Four second Compound inv order Lower Bound
-- statement:
--   The Spherical Hecke construction uses the projective Dominant rank Four second Compound inv order Lower Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/Hecke/CartanDecomposition.lean#L2938-L2984
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/Hecke/CartanDecomposition.lean#L2938-L2984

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

theorem QEC.Coding.HighDimensionalExpander.SphericalHecke.projectiveDominant_rankFour_secondCompound_inv_orderLowerBound
    {k : Type u} [Field k]
    (weight : ProjectiveDominantCoweight 3) :
    MatrixOrderLowerBound
      ((-((weight.toDominant.exponent (0 : Fin 4) +
        weight.toDominant.exponent (1 : Fin 4) : ℕ) : ℤ) : ℤ) :
        WithTop ℤ)
      (((rankFourSecondCompoundGeneralLinear
          (dominantGeneralLinear k weight.toDominant))⁻¹ :
          GL (Fin 6) (LocalFunctionField k)) :
        Matrix (Fin 6) (Fin 6) (LocalFunctionField k)) := by sorry
