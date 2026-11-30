-- Prove2me | Theorems.hex_46.hex_c4.Thm_P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__Fold_schurM_eq_5aeb08d446e3
-- name    : P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__Fold_schurM_eq_5aeb08d446e3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:11:52.472079+00:00
-- url     : https://prove2.me/theorems/46c41ac6-73ad-5ebd-a767-f87689f544a6
-- title:
--   P2 M Global Theory Companion Theory SW Pi Localization  Fold schur M eq 5aeb08d446e3: P2 M Global Theory Companion Theory SW Pi Localization  Fold schur M eq 5aeb08d446e3
-- statement:
--   The P2 M Global Theory Companion Theory SW Pi Localization  Fold schur M eq 5aeb08d446e3 construction uses the P2 M Global Theory Companion Theory SW Pi Localization  Fold schur M eq 5aeb08d446e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/GramFiberConsProductPushforward.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/GramFiberConsProductPushforward.lean#L39-L40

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

theorem P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__Fold_schurM_eq_5aeb08d446e3 (t : F) (a : R → Rˣ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) (R ⊗[F] E))
    (i j : Fin n) : schurM R σ t a S i j = S i.succ j.succ - qM R σ t (cvec R t a S) i j := by sorry

alias «GlobalTheory».«CompanionTheory».«SW».«PiLocalization₂».«Fold».«schurM_eq» := P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__Fold_schurM_eq_5aeb08d446e3
