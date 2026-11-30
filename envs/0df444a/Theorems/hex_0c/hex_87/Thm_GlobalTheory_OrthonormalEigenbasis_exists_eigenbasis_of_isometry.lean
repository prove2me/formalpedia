-- Prove2me | Theorems.hex_0c.hex_87.Thm_GlobalTheory_OrthonormalEigenbasis_exists_eigenbasis_of_isometry
-- name    : GlobalTheory.OrthonormalEigenbasis.exists_eigenbasis_of_isometry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:18:23.103718+00:00
-- url     : https://prove2.me/theorems/0c871eca-de7c-4fde-82a4-87bb950ddaac
-- title:
--   Orthonormal Eigenbasis: exists eigenbasis of isometry
-- statement:
--   The Orthonormal Eigenbasis construction uses the exists eigenbasis of isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOrthonormalEigenbasis.lean#L9-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOrthonormalEigenbasis.lean#L9-L72

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_e3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrthonormalEigenbasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module.End
open GlobalTheory GlobalTheory.OrthonormalEigenbasis

theorem GlobalTheory.OrthonormalEigenbasis.exists_eigenbasis_of_isometry {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (a : E →ₗ[ℂ] E) (ha : ∀ x y, inner ℂ (a x) (a y) = inner ℂ x y) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E) (l : Fin (Module.finrank ℂ E) → ℂ),
      ∀ i, a (b i) = l i • b i := by sorry
