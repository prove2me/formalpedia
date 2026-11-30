-- Prove2me | Theorems.hex_1e.hex_c7.Thm_P2M_GlobalTheory_UnitLSeg_isUnitarisable_of_equiv__50305951e034
-- name    : P2M_GlobalTheory_UnitLSeg_isUnitarisable_of_equiv__50305951e034
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:04:17.222429+00:00
-- url     : https://prove2.me/theorems/1ec744f6-8067-576f-8c5f-3e1ec4c45897
-- title:
--   P2 M Global Theory Unit LSeg is Unitarisable of equiv  50305951e034: P2 M Global Theory Unit LSeg is Unitarisable of equiv  50305951e034
-- statement:
--   The P2 M Global Theory Unit LSeg is Unitarisable of equiv  50305951e034 construction uses the P2 M Global Theory Unit LSeg is Unitarisable of equiv  50305951e034 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitarySegmentOfCentralUnit.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitarySegmentOfCentralUnit.lean#L66-L73

import Mathlib
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
import Definitions.hex_b3.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GenericUnlinkedGL_7c69bd7ad8e4964f
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_56.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrableStatement
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_9d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameter
import Definitions.hex_65.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TemperedProductOfSquareIntegrable_18c0854f52a74ae8
import Definitions.hex_eb.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySegmentOfCentralUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.UnitLSeg
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_UnitLSeg_isUnitarisable_of_equiv__50305951e034 {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G V} {σ : Representation ℂ G W} (E : π.Equiv σ) (h : IsUnitarisable σ) : IsUnitarisable π := by sorry

alias «GlobalTheory».«UnitLSeg».«isUnitarisable_of_equiv'» := P2M_GlobalTheory_UnitLSeg_isUnitarisable_of_equiv__50305951e034
