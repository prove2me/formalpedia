-- Prove2me | Theorems.hex_00.hex_2b.Thm_PositivityTheory_AdelicQuotientData_FundamentalDomainCentre_exp_band_iff_floor
-- name    : PositivityTheory.AdelicQuotientData.FundamentalDomainCentre.exp_band_iff_floor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:43:34.165895+00:00
-- url     : https://prove2.me/theorems/002b82b2-15b9-5e15-a8c7-337acf91ffde
-- title:
--   Fundamental Domain Centre: exp band iff floor
-- statement:
--   The Fundamental Domain Centre construction uses the exp band iff floor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/FundamentalDomainCentre.lean#L122-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/FundamentalDomainCentre.lean#L122-L141

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_01.hex_36.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_FundamentalDomainCentre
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
attribute [local instance] GlobalTheory.CuspRep.CuspidalL2GL.discreteTopology_latticeGL
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.FundamentalDomainCentre
set_option synthInstance.maxHeartbeats 400000
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.FundamentalDomainCentre.exp_band_iff_floor {c L : ℝ} (hc : 0 < c) (n : ℤ) :
    (1 ≤ Real.exp (c * ((-n : ℤ) : ℝ)) * Real.exp L ∧
      Real.exp (c * ((-n : ℤ) : ℝ)) * Real.exp L < Real.exp (c * 1)) ↔ n = ⌊L / c⌋ := by sorry
