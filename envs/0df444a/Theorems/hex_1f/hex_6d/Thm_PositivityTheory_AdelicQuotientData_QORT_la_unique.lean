-- Prove2me | Theorems.hex_1f.hex_6d.Thm_PositivityTheory_AdelicQuotientData_QORT_la_unique
-- name    : PositivityTheory.AdelicQuotientData.QORT.la_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:14:43.143643+00:00
-- url     : https://prove2.me/theorems/1f6d6edb-20c7-5114-a1d0-9e3e2a1bb28a
-- title:
--   QORT: la unique
-- statement:
--   The QORT construction uses the la unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CuspOrthogonalityOf.lean#L43-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CuspOrthogonalityOf.lean#L43-L59

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_3b.hex_08.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_SameSatakeOfProjection
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_20.hex_3d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CuspOrthogonalityOf
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
open scoped ENNReal ComplexConjugate InnerProductSpace
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep.CuspidalL2GL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.QORT
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.QORT.la_unique (hD0 : D0) (hk : 1 ≤ k) (g : GA E k) :
    ∃! n : ℤ, splitCentre E k 1 ^ n * g ∈ band E k := by sorry
