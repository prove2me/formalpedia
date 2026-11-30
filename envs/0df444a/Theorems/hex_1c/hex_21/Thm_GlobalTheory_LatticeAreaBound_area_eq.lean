-- Prove2me | Theorems.hex_1c.hex_21.Thm_GlobalTheory_LatticeAreaBound_area_eq
-- name    : GlobalTheory.LatticeAreaBound.area_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:36:14.883667+00:00
-- url     : https://prove2.me/theorems/1c21ab84-db2b-549c-a787-4deef75bfa70
-- title:
--   Lattice Area Bound: area eq
-- statement:
--   The Lattice Area Bound construction uses the area eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AreaBoundedOfDiscrEqOne.lean#L26-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AreaBoundedOfDiscrEqOne.lean#L26-L47

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_47.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AreaBoundedOfDiscrEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators UpperHalfPlane Real
open GlobalTheory GlobalTheory.LatticeAreaBound

theorem GlobalTheory.LatticeAreaBound.area_eq {Λ : AddSubgroup ℂ} {a : ℂ} {τ : ℍ} (ha : a ≠ 0)
    (h : ∀ x, x ∈ Λ ↔ ∃ m n : ℤ, a * (m * (τ : ℂ) + n) = x) :
    area Λ = ‖a‖ ^ 2 * τ.im := by sorry
