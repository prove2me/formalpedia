-- Prove2me | Theorems.hex_08.hex_6b.Thm_GlobalTheory_InertNbr_exists_adapted
-- name    : GlobalTheory.InertNbr.exists_adapted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:27:07.001793+00:00
-- url     : https://prove2.me/theorems/086bef90-ce29-5394-9516-2078ee059d9b
-- title:
--   Inert Nbr: exists adapted
-- statement:
--   The Inert Nbr construction uses the exists adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L20-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L20-L90

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {R : Type} [CommRing R] {n : ℕ}

theorem GlobalTheory.InertNbr.exists_adapted (S : Subring R) {ε : R} (hε : ε * ε = ε) (hεS : ε ∈ S) {u u' : Fin n → R} (hu : ∀ i, u' i * u i = 1)
    (b : GL (Fin n) R) (hb : ε • (b.1 - 1) = b.1 - 1)
    (hD : GlobalTheory.DivDual.Dv (fun z => ∀ i, z i ∈ S) (· ∈ S) ε u b.1) :
    ∃ k : GL (Fin n) R, (∀ i j, k.1 i j ∈ S) ∧ (∀ i j, (k⁻¹).1 i j ∈ S) ∧
      ∀ z : Fin n → R, (∀ i, ((b⁻¹).1 *ᵥ z) i ∈ S) ↔ ∀ i, (ε * u' i + (1 - ε)) * ((k⁻¹).1 *ᵥ z) i ∈ S := by sorry
