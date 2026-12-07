-- Prove2me | Theorems.hex_32.hex_40.Thm_Kyprianou_Ch10_Round20_zero_scale_ae_eq_qscale
-- name    : Kyprianou.Ch10.Round20.zero_scale_ae_eq_qscale
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T17:33:22.94283+00:00
-- url     : https://prove2.me/theorems/3240e597-0675-5097-bd3b-c74802379a0b
-- title:
--   Almost-everywhere Laplace uniqueness for the zero-scale function
-- statement:
--   The zero-scale function of a strictly positive mechanism agrees almost everywhere with the canonical Q-scale function of the same mechanism. This is the Laplace uniqueness that the zero-scale condition actually allows, and it is the first of the three ingredients needed to close the Exercise 10.2(ii) leaf in its own terms rather than in a reduced form. The condition IsZeroScaleFunction T W is an almost-everywhere condition: it says that W is nonnegative and that the Laplace transform of W on the positive half-line is the reciprocal of the mechanism. Kyprianou.Ch10.Bridges.zero_scale_single_point_change, which is Proved, records that the condition is invariant under an arbitrary change of W at a single point, so the identification cannot be pointwise and the target here is deliberately almost everywhere. The conclusion of the Exercise 10.2(ii) leaf is an integral of a function of W and is therefore itself invariant under changes of W on a null set, so the almost-everywhere form is exactly the form the leaf needs. The proof route is the already-Proved almost-everywhere Laplace uniqueness of AvramDividend.Classical.avram_laplace_ae_zero_of_signed_20261026: the zero-scale identity of W and the Laplace identity carried by IsQScale psi 0 V are converted to real integrals, their difference has a vanishing Laplace transform, and the donor delivers the conclusion. The one ingredient not yet supplied by any card is the measurability of the zero-scale function itself, which is why it appears here as the explicit hypothesis hWmeas; Mathlib at the pinned revision has no lemma that a positive nonnegative integral forces measurability, so that step must be developed separately. Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty development of the Exercise 10.2 lane

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_a9.hex_ef.Thm_AvramDividend_Classical_avram_laplace_ae_zero_of_signed_20261026

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)

/-- The zero-scale function of a strictly positive mechanism agrees almost everywhere with
    the canonical Q-scale function of the same mechanism.

    This is the Laplace uniqueness that the zero-scale condition actually allows. The
    condition `IsZeroScaleFunction T W` is an almost-everywhere condition: it says that W
    is nonnegative and that the Laplace transform of W on the positive half-line is the
    reciprocal of the mechanism, and `Kyprianou.Ch10.Bridges.zero_scale_single_point_change`
    (Proved) records that it is invariant under an arbitrary change of W at a single point.
    The identification therefore cannot be pointwise, and the target of this card is
    deliberately almost everywhere.

    The proof uses the almost-everywhere Laplace uniqueness of
    `AvramDividend.Classical.avram_laplace_ae_zero_of_signed_20261026` (Proved): the
    zero-scale identity of W and the Laplace identity carried by `IsQScale psi 0 V` are
    converted to real integrals, their difference has a vanishing Laplace transform, and the
    donor gives the conclusion. -/

theorem Kyprianou.Ch10.Round20.zero_scale_ae_eq_qscale
    (T : Mechanism.Parameters) (ψ V : ℝ → ℝ) (W : Time → ℝ)
    (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T (Real.toNNReal θ))
    (hV : IsQScale ψ 0 V)
    (hW : IsZeroScaleFunction T W)
    (hPhi : Phi ψ 0 = 0)
    (hpos : ∀ θ : ℝ, 0 < θ → 0 < ψ θ)
    (hWmeas : Measurable W) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))),
      W (Real.toNNReal x) = V x := by
  sorry
