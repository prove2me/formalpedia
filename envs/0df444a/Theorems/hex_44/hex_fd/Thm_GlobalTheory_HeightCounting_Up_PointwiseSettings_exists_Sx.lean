-- Prove2me | Theorems.hex_44.hex_fd.Thm_GlobalTheory_HeightCounting_Up_PointwiseSettings_exists_Sx
-- name    : GlobalTheory.HeightCounting.Up.PointwiseSettings.exists_Sx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:20:58.551646+00:00
-- url     : https://prove2.me/theorems/44fd4edb-8fe1-53b1-b432-564a9bd7510e
-- title:
--   Pointwise Settings: exists Sx
-- statement:
--   The Pointwise Settings construction uses the exists Sx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReductionSeriesB0.lean#L22-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReductionSeriesB0.lean#L22-L41

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_29.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharacterGridDataStatement
import Definitions.hex_0c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsToricCharactersInTwistCoefficientRingsStatement
import Definitions.hex_ee.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowCuspMultiplicityInputStatement
import Definitions.hex_a0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistRingsCharactersClassGroupsStatement
import Definitions.hex_f4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBasisCoordLattice
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNatCastNotMem
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChebSplitNd
import Definitions.hex_e7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormLeOneOfMemClC
import Definitions.hex_c9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideDataOverSetLevelsStatement
import Definitions.hex_32.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConductorPrimesInLowSetStatement
import Definitions.hex_e1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionSeriesB0
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.PointwiseSettings
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

theorem GlobalTheory.HeightCounting.Up.PointwiseSettings.exists_Sx (D : D7) : ∃ Sx : Finset (PlE D.host), (∀ p ∈ lowAll D, placesOver D.host.E p ⊆ ↑Sx) ∧
    OverSet D Sx (lowAll D) ∧ (∀ P P', P ∈ Sx → IsConjPl D.host P P' → P' ∈ Sx) := by sorry
