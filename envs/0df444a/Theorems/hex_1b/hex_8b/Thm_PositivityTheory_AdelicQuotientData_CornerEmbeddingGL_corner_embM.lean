-- Prove2me | Theorems.hex_1b.hex_8b.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_corner_embM
-- name    : PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.corner_embM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:17.819241+00:00
-- url     : https://prove2.me/theorems/1b8ba252-06b4-5598-aae8-52428e61bc07
-- title:
--   Corner Embedding GL: corner emb M
-- statement:
--   The Corner Embedding GL construction uses the corner emb M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L119-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L119-L128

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
variable {R : Type} [CommRing R] {k m : ℕ}
variable {ι : GL (Fin k) R →* GL (Fin m) R}

theorem PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.corner_embM {S : Type} [CommRing S] (s : R →ₙ+* S) (A : Matrix (Fin k) (Fin k) R) :
    (1 - matN m s 1 + matN m s (embM m A) : Matrix (Fin m) (Fin m) S) = embM m (1 - matN k s 1 + matN k s A) := by sorry
