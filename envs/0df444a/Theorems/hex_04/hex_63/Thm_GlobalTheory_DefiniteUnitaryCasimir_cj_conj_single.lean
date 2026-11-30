-- Prove2me | Theorems.hex_04.hex_63.Thm_GlobalTheory_DefiniteUnitaryCasimir_cj_conj_single
-- name    : GlobalTheory.DefiniteUnitaryCasimir.cj_conj_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:44:45.539558+00:00
-- url     : https://prove2.me/theorems/0463c67a-888f-5e8d-9cc3-fcb1d6944ead
-- title:
--   Definite Unitary Casimir: cj conj single
-- statement:
--   The Definite Unitary Casimir construction uses the cj conj single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticGelfandInvariantEqNegSumSqDefinite.lean#L91-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticGelfandInvariantEqNegSumSqDefinite.lean#L91-L106

import Mathlib
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_d5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticGelfandInvariantEqNegSumSqDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.DefiniteUnitaryCasimir
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.UnitaryLieComplexification
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.DefiniteUnitaryCasimir.cj_conj_single (B : Matrix (Fin n) (Fin n) ℂ) (hB : IsUnit B.det) (h : J = Bᴴ * B ∨ J = -(Bᴴ * B))
    (a b : Fin n) : cj J (B⁻¹ * single a b 1 * B) = -(B⁻¹ * single b a 1 * B) := by sorry
