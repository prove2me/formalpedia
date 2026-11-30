-- Prove2me | Theorems.hex_0d.hex_97.Thm_GroundTheory_BlockD_SatakeBound_isCosetRep_map
-- name    : GroundTheory.BlockD.SatakeBound.isCosetRep_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:47:16.901176+00:00
-- url     : https://prove2.me/theorems/0d97237c-0650-543b-8546-081e2b3b1c36
-- title:
--   Satake Bound: is Coset Rep map
-- statement:
--   The Satake Bound construction uses the is Coset Rep map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundReps.lean#L27-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundReps.lean#L27-L51

import Mathlib
import Definitions.hex_b0.hex_17.Def_Formalism_UnipotentAdelicQuotients_ThmBInSatake
import Definitions.hex_dc.hex_5b.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
import Definitions.hex_9f.hex_43.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.SatakeBound
open HeckeCharacterZeroLocus.ThmBIn
variable {G : Type} [Group G] {K : Subgroup G} {α : G} {R : Finset G}

theorem GroundTheory.BlockD.SatakeBound.isCosetRep_map (h : IsCosetRep (K : Set G) α R) (φ : G ≃* G) (hφ : ∀ g, φ g ∈ K ↔ g ∈ K) :
    IsCosetRep (K : Set G) (φ α) (R.map φ.toEquiv.toEmbedding) := by sorry
