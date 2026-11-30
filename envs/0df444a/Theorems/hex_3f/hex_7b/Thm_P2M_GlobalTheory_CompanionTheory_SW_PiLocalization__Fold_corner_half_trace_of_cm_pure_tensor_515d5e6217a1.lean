-- Prove2me | Theorems.hex_3f.hex_7b.Thm_P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__Fold_corner_half_trace_of_cm_pure_tensor_515d5e6217a1
-- name    : P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__Fold_corner_half_trace_of_cm_pure_tensor_515d5e6217a1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:11:50.096135+00:00
-- url     : https://prove2.me/theorems/3f7bdeff-aa04-54b7-adbe-f1e9f9877d51
-- title:
--   P2 M Global Theory Companion Theory SW Pi Localization  Fold corner half trace of cm pure tensor 515d5e6217a1: P2 M Global Theory Companion Theory SW Pi Localization  Fold corner half trace of cm pure
-- statement:
--   The P2 M Global Theory Companion Theory SW Pi Localization  Fold corner half trace of cm pure tensor 515d5e6217a1 construction uses the P2 M Global Theory Companion Theory SW Pi Localization  Fold corner half trace of cm pure tensor 515d5e6217a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/GramFiberConsProductPushforward.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/GramFiberConsProductPushforward.lean#L59-L63

import Mathlib
import Definitions.hex_c1.hex_ee.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StageData
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_d9.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphTensorProductMeasureStatement
import Definitions.hex_ad.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorelStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_a7.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberConsProductIntegralStatement
import Definitions.hex_de.hex_d7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberConsProductDisintegrationStatement
import Definitions.hex_1e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasureGeneralRankExtensionStatement
import Definitions.hex_af.hex_2c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberConsProductFubiniStatement
import Definitions.hex_1d.hex_c1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasureConsProductStatement
import Definitions.hex_e3.hex_a2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberConsProductPushforward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PiLocalization₂ NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PiLocalization₂ GlobalTheory.CompanionTheory.SW.PiLocalization₂.Fold
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__Fold_corner_half_trace_of_cm_pure_tensor_515d5e6217a1 (hσ : IsCMExt F E σ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) (R ⊗[F] E)) (x : R)
    (h : S 0 0 = x ⊗ₜ[F] (1 : E)) : s0 R S = x := by sorry

alias «GlobalTheory».«CompanionTheory».«SW».«PiLocalization₂».«Fold».«corner_half_trace_of_cm_pure_tensor» := P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__Fold_corner_half_trace_of_cm_pure_tensor_515d5e6217a1
