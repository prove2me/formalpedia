-- Prove2me | Theorems.hex_04.hex_f8.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_map_emb
-- name    : PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.map_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:23:57.741775+00:00
-- url     : https://prove2.me/theorems/04f88875-8c51-51d6-aece-383ab72d354b
-- title:
--   Corner Embedding GL: map emb
-- statement:
--   The Corner Embedding GL construction uses the map emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L110-L117

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_8a.hex_e5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CornerEmbeddingGL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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

theorem PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.map_emb {S : Type} [CommRing S] (p : R →+* S) {ιS : GL (Fin k) S →* GL (Fin m) S} (hι : IsEmb ι)
    (hS : IsEmb ιS) (g : GL (Fin k) R) :
    GeneralLinearGroup.map p (ι g) = ιS (GeneralLinearGroup.map p g) := by sorry
