-- Prove2me | solution 1 for GlobalTheory.DualWeyl.span_evSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:42:55.202136+00:00
-- url     : https://prove2.me/submissions/791b25c7-b5b5-4752-aca0-e189f83db55e

import Mathlib
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPNabStdOfIsBasisAt
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain MeasureTheory
open Formalism.GradedWeylDivisibility (dualWeyl rowAct initMinor lpMinor hw shapeDeg colW initW nuNext ssIdx)
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.DualWeyl
variable {N : ℕ}
variable {la : Fin N → ℕ}
namespace GlobalTheory.DualWeyl
theorem _root_.solution : Submodule.span ℂ (Set.range fun g : UN N => evSpace la g.1) = ⊤ := by
  refine Submodule.span_eq_top_of_ne_zero fun z hz => ?_
  obtain ⟨f, rfl⟩ := (toSpace la).surjective z
  by_contra h
  push Not at h
  refine hz ?_
  rw [(toSpace la).map_eq_zero_iff]
  exact Subtype.ext (eq_zero_of_evalAt_unitary f.2 fun g => h _ ⟨g, rfl⟩)
end GlobalTheory.DualWeyl
