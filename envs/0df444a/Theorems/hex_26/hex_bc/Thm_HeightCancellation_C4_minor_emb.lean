-- Prove2me | Theorems.hex_26.hex_bc.Thm_HeightCancellation_C4_minor_emb
-- name    : HeightCancellation.C4.minor_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:55:41.725236+00:00
-- url     : https://prove2.me/theorems/26bc8bcb-5d83-5137-a52a-923440a0d653
-- title:
--   C4: minor emb
-- statement:
--   The C4 construction uses the minor emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/JacobiBlocks.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/JacobiBlocks.lean#L67-L77

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_fb.hex_9c.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeightCancellation HeightCancellation.C4
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB SquareStatements.Sing
open scoped ComplexOrder

theorem HeightCancellation.C4.minor_emb {R : Type} [CommRing R] {N k : ℕ} (T : Matrix (Fin N) (Fin N) R) (C : Finset (Fin N))
    (f : Fin k → Fin N) (hf : StrictMono f) (hC : ∀ a, a ∈ C ↔ ∃ s, f s = a) :
    minorIJ T C C = (T.submatrix f f).det := by sorry
