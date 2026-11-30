-- Prove2me | Theorems.hex_2c.hex_c1.Thm_GlobalTheory_PerpFrameTranslate_isPerpEmb_base
-- name    : GlobalTheory.PerpFrameTranslate.isPerpEmb_base
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:02:09.845825+00:00
-- url     : https://prove2.me/theorems/2cc1154a-3b28-5214-8601-8afb362da1de
-- title:
--   Perp Frame Translate: is Perp Emb base
-- statement:
--   The Perp Frame Translate construction uses the is Perp Emb base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIsOrthogonalComplementIsometryEmbeddingTra.lean#L61-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIsOrthogonalComplementIsometryEmbeddingTra.lean#L61-L89

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_48.hex_21.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsOrthogonalComplementIsometryEmbeddingTra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PerpFrameTranslate
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
variable {P Q P' Q' : ℕ}

theorem GlobalTheory.PerpFrameTranslate.isPerpEmb_base (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)) (he : SignCompat e)
    (j₀ : UpqT P' Q' → UpqT P Q) (hj : IsBlockEmb e j₀) :
    IsPerpEmb (baseVec e) (incl e) j₀ := by sorry
