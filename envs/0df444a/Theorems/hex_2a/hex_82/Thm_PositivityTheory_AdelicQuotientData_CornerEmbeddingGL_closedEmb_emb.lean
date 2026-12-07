-- Prove2me | Theorems.hex_2a.hex_82.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_closedEmb_emb
-- name    : PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.closedEmb_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:32.11931+00:00
-- url     : https://prove2.me/theorems/2a8251ab-05c5-54eb-b473-f0004a2db036
-- title:
--   Corner Embedding GL: closed Emb emb
-- statement:
--   The Corner Embedding GL construction uses the closed Emb emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L209-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L209-L227

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_8a.hex_e5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CornerEmbeddingGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {k m : ℕ}
variable {ι : GL (Fin k) R →* GL (Fin m) R}

theorem PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.closedEmb_emb (h : k ≤ m) (hι : IsEmb ι) : IsClosedEmbedding ι := by sorry
