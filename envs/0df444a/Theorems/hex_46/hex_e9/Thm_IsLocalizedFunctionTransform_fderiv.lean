-- Prove2me | Theorems.hex_46.hex_e9.Thm_IsLocalizedFunctionTransform_fderiv
-- name    : IsLocalizedFunctionTransform.fderiv
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:45:06.892778+00:00
-- url     : https://prove2.me/theorems/46e939da-aa47-4123-abb1-2df2bfb89956
-- title:
--   Directional differentiation is localized on compact sets
-- statement:
--   Let $X$ be a proper real normed space, let $U$ be a real normed space, and let $a\in X$ be a fixed direction. Write $D_a\varphi(x)=D\varphi(x)[a]$ for the operator given by the Fréchet derivative applied to $a$, using the totalized derivative of the formalization. For every compact $K\subseteq X$, there is a compact $L\subseteq X$ such that for any two fields $\varphi,\psi:X\to U$,
--
--   $$
--   \varphi|_L=\psi|_L\ \Longrightarrow\ (D_a\varphi)|_K=(D_a\psi)|_K.
--   $$
--
--   This locality property allows a field to be replaced by a test field near a compact set when computing its derivative there.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Mathematics/VariationalCalculus/IsLocalizedfunctionTransform.lean#L228-L243

import Definitions.hex_5c.hex_d9.Def_Physlib_Mathematics_Calculus_AdjFDeriv
import Definitions.hex_80.hex_33.Def_Physlib_Mathematics_InnerProductSpace_Adjoint
import Definitions.hex_05.hex_01.Def_Physlib_Mathematics_InnerProductSpace_Basic
import Definitions.hex_9e.hex_00.Def_Physlib_Mathematics_InnerProductSpace_Calculus
import Definitions.hex_c4.hex_ba.Def_Physlib_Mathematics_VariationalCalculus_IsLocalizedfunctionTransform
import Definitions.hex_24.hex_d4.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Basic
import Definitions.hex_ed.hex_2d.Def_Physlib_SpaceAndTime_Time_Basic
import Definitions.hex_da.hex_5e.Def_Physlib_SpaceAndTime_Time_InnerProductSpace
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-
Copyright (c) 2025 Tomas Skrivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomas Skrivan, Joseph Tooby-Smith
-/

/-!

# Localized function transforms

In this module we define a locality property for function transforms, `F : (X → U) → (Y → V)`.
The locality property `IsLocalizedFunctionTransform`, says that for every compact
set `K` in `Y` there exists a compact set `L` of `X`, such that if `φ` and `φ'` are equal on `L`,
then `F φ` and `F φ'` are equal on `K`.

-/

open InnerProductSpace MeasureTheory ContDiff

variable
  {X} [NormedAddCommGroup X]
  {Y} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasureSpace Y]
  {Z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {U}
  {V}

theorem IsLocalizedFunctionTransform.fderiv [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedSpace ℝ X] [ProperSpace X] {dx : X} :
    IsLocalizedFunctionTransform fun (φ : X → U) x => (fderiv ℝ φ x) dx := by sorry
