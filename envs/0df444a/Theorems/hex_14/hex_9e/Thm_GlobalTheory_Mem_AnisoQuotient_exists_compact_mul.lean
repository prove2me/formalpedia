-- Prove2me | Theorems.hex_14.hex_9e.Thm_GlobalTheory_Mem_AnisoQuotient_exists_compact_mul
-- name    : GlobalTheory.Mem.AnisoQuotient.exists_compact_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:12:49.20949+00:00
-- url     : https://prove2.me/theorems/149e912e-9762-530d-86c8-05bd6590b950
-- title:
--   Aniso Quotient: exists compact mul
-- statement:
--   The Aniso Quotient construction uses the exists compact mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L312-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L312-L322

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AnisoQuotient

theorem GlobalTheory.Mem.AnisoQuotient.exists_compact_mul {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {n : ℕ}
    {C : Set A} (hC : IsCompact C) {𝓒 : Set (Matrix (Fin n) (Fin n) A)} (h𝓒 : 𝓒.Finite) :
    ∃ C' : Set A, IsCompact C' ∧ ∀ M ∈ 𝓒, ∀ P Q : Matrix (Fin n) (Fin n) A, (∀ a b, P a b ∈ C) → (∀ a b, Q a b ∈ C) →
      ∀ a b, (P * M * Q) a b ∈ C' := by sorry
