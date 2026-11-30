-- Prove2me | Theorems.hex_1d.hex_89.Thm_GlobalTheory_DualWeyl_mem_colLat_iff
-- name    : GlobalTheory.DualWeyl.mem_colLat_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:55:26.065302+00:00
-- url     : https://prove2.me/theorems/1d89b747-f84a-56ea-b38e-cb07fd20ccf4
-- title:
--   Dual Weyl: mem col Lat iff
-- statement:
--   The Dual Weyl construction uses the mem col Lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUnitaryMulTriangular.lean#L736-L742
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUnitaryMulTriangular.lean#L736-L742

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
open Formalism.L2.DIV (colLat IsBasisAt toK gLat)
open Formalism.HermitianLatticesTheory (localization₂)
variable {K : Type} [Field K] [NumberField K] {la : Fin N → ℕ}
omit [NumberField K]

theorem GlobalTheory.DualWeyl.mem_colLat_iff (B : GL (Fin N) K) (x : Fin N → K) :
    x ∈ colLat B ↔ ∃ c : Fin N → 𝓞 K, (B : Matrix (Fin N) (Fin N) K) *ᵥ (fun j => (c j : K)) = x := by sorry
