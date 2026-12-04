-- Prove2me | Theorems.hex_0b.hex_fe.Thm_GlobalTheory_LocalIsometryEqualRank_exists_of_frames
-- name    : GlobalTheory.LocalIsometryEqualRank.exists_of_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:46:55.074539+00:00
-- url     : https://prove2.me/theorems/0bfeaf6b-b6e1-552c-a248-7bc3cc66c09d
-- title:
--   Local Isometry Equal Rank: exists of frames
-- statement:
--   The Local Isometry Equal Rank construction uses the exists of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalIsometry.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalIsometry.lean#L11-L31

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_6a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalIsometryEqualRank

theorem GlobalTheory.LocalIsometryEqualRank.exists_of_frames {A : Type} [CommRing A] (σ : A →+* A) {m n : ℕ} (hr : m = n)
    (J : Matrix (Fin n) (Fin n) A) (J' : Matrix (Fin m) (Fin m) A) (h : GL (Fin n) A) (h' : GL (Fin m) A)
    (h2 : (h.1.map σ)ᵀ * J * h.1 = 1) (h2' : (h'.1.map σ)ᵀ * J' * h'.1 = 1) (S : Subring A) :
    ∃ (φ : Matrix (Fin m) (Fin n) A) (ψ : Matrix (Fin n) (Fin m) A), φ * ψ = 1 ∧ ψ * φ = 1 ∧
      ((φ.map σ)ᵀ * J' : Matrix (Fin n) (Fin m) A) * φ = J ∧
      ∀ x, (∀ i, (h⁻¹).1.mulVec x i ∈ S) ↔ (∀ i, (h'⁻¹).1.mulVec (φ.mulVec x) i ∈ S) := by sorry
