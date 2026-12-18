-- Prove2me | Theorems.hex_06.hex_44.Thm_PositivityTheory_AdelicQuotientData_QORT_lattice_sum
-- name    : PositivityTheory.AdelicQuotientData.QORT.lattice_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:15:05.817513+00:00
-- url     : https://prove2.me/theorems/0644391c-96b7-5c2c-af59-5766d202b62d
-- title:
--   QORT: lattice sum
-- statement:
--   The QORT construction uses the lattice sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CuspOrthogonalityOf.lean#L88-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CuspOrthogonalityOf.lean#L88-L107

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

theorem PositivityTheory.AdelicQuotientData.QORT.lattice_sum (hD0 : D0) (hN3 : N3) (hk : 1 ≤ k) {β : GA E k → ℝ≥0∞} (hβ : IsWt (nuB E k k) β)
    (g : GA E k) : ∑' l : latticeGL E k, (band E k).indicator β ((l : GA E k) * g) = 1 := by sorry
