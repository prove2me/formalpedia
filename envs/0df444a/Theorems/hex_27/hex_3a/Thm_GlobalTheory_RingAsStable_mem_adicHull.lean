-- Prove2me | Theorems.hex_27.hex_3a.Thm_GlobalTheory_RingAsStable_mem_adicHull
-- name    : GlobalTheory.RingAsStable.mem_adicHull
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:50:13.004117+00:00
-- url     : https://prove2.me/theorems/273a01ab-318c-5ff1-b6a9-866cb30e7851
-- title:
--   Ring As Stable: mem adic Hull
-- statement:
--   The Ring As Stable construction uses the mem adic Hull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisUniformizerRingStable.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisUniformizerRingStable.lean#L20-L23

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_0f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RingAsStable
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
variable {R : Type} [CommRing R]

theorem GlobalTheory.RingAsStable.mem_adicHull {C : Subring R} {π a : R} :
    a ∈ adicHull C π ↔ ∀ m : ℕ, ∃ p ∈ C, π ^ m ∣ p - a := by sorry
