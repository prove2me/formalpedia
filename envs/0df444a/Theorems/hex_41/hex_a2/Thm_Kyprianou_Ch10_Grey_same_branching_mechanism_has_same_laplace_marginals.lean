-- Prove2me | Theorems.hex_41.hex_a2.Thm_Kyprianou_Ch10_Grey_same_branching_mechanism_has_same_laplace_marginals
-- name    : Kyprianou.Ch10.Grey.same_branching_mechanism_has_same_laplace_marginals
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:09:57.103703+00:00
-- url     : https://prove2.me/theorems/41a234a4-fd86-55cd-84c2-b63615f0d90e
-- title:
--   The same branching mechanism gives the same affine Laplace marginals
-- statement:
--   The genuine affine transforms make their cumulants continuous in the Laplace parameter. Uniqueness for the common ODE identifies all of those transforms, including at the zero parameter.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.same_branching_mechanism_has_same_laplace_marginals
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Y : CSBPRaw Ω₁) (Z : CSBPRaw Ω₂) (T : Mechanism.Parameters)
    (u v : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (hv : Mechanism.HasCumulantODE v T)
    (hYu : ∀ x t q : Time, laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass))
    (hZv : ∀ x t q : Time, laplace Z x t q = expNegMass (v t q).toNNReal (x : Mass))
    (x t q : Time) :
    laplace Y x t q = laplace Z x t q := by sorry
