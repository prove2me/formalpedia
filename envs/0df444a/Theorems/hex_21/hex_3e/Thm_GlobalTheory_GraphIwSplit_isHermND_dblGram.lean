-- Prove2me | Theorems.hex_21.hex_3e.Thm_GlobalTheory_GraphIwSplit_isHermND_dblGram
-- name    : GlobalTheory.GraphIwSplit.isHermND_dblGram
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:57:21.298809+00:00
-- url     : https://prove2.me/theorems/213eee98-76c9-5879-b05b-3b6193d36c66
-- title:
--   Graph Iw Split: is Herm ND dbl Gram
-- statement:
--   The Graph Iw Split construction uses the is Herm ND dbl Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GraphElementIwasawaSplitPlace.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GraphElementIwasawaSplitPlace.lean#L10-L18

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasIwasawaDecompositionDoubledSplitPlace
import Definitions.hex_41.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GraphElementIwasawaSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open Formalism.UG (GLint)
open GlobalTheory GlobalTheory.GraphIwSplit

theorem GlobalTheory.GraphIwSplit.isHermND_dblGram {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ J) : IsHermND σ (dblGram finSumFinEquiv J) := by sorry
