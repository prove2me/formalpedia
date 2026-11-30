-- Prove2me | Theorems.hex_31.hex_ca.Thm_Kyprianou_Ch05_compactUniformIntegralError
-- name    : Kyprianou.Ch05.compactUniformIntegralError
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:58:06.693036+00:00
-- url     : https://prove2.me/theorems/31ca8c09-5e90-4d6b-9769-94f83c7717a1
-- title:
--   compactUniformIntegralError
-- statement:
--   Uniform approximation on the support controls the difference of integrals by error times mass.
-- source:
--   Kyprianou (2006), Theorem 5.13, compact moment proof.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.compactUniformIntegralError
    (μ : Measure Real) [IsFiniteMeasure μ]
    (hs : ∀ᵐ z ∂μ, z ∈ Icc (0 : Real) 1)
    (f g : Real → Real) (hf : Integrable f μ) (hg : Integrable g μ)
    (δ : Real) (hδ : ∀ z ∈ Icc (0 : Real) 1, |f z - g z| ≤ δ) :
    |(∫ z, f z ∂μ) - (∫ z, g z ∂μ)| ≤ δ * μ.real univ := by sorry
