-- Prove2me | Theorems.hex_22.hex_65.Thm_GlobalTheory_CompanionTheory_SW_IsoCount_actW_smul
-- name    : GlobalTheory.CompanionTheory.SW.IsoCount.actW_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:53:41.587264+00:00
-- url     : https://prove2.me/theorems/22652349-4804-5826-ace0-245d588db6c9
-- title:
--   Iso Count: act W smul
-- statement:
--   The Iso Count construction uses the act W smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HyperbolicFiniteVolumeIntegralBound.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HyperbolicFiniteVolumeIntegralBound.lean#L15-L17

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_eb.hex_96.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GeomSumIntLe
import Definitions.hex_87.hex_8f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FlowLatticeCountBoundedStatement
import Definitions.hex_78.hex_8f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicFundamentalDomainCoverStatement
import Definitions.hex_c8.hex_3d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicFiniteVolumeIntegralBound
import Theorems.hex_58.hex_da.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_actW_smul
import Theorems.hex_5d.hex_e9.Thm_GlobalTheory_CompanionTheory_SW_IsoMain_actW_smul
import Theorems.hex_91.hex_92.Thm_GlobalTheory_CompanionTheory_SW_Iwa_actW_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.IsoCount

theorem GlobalTheory.CompanionTheory.SW.IsoCount.actW_smul {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E)
    {M n : ℕ} (J : Matrix (Fin M) (Fin M) E) (h : HA R σ J) (a : R ⊗[F] E) (X : Fin n → Fin M → R ⊗[F] E) :
    actW R σ J h (a • X) = a • actW R σ J h X := by sorry
