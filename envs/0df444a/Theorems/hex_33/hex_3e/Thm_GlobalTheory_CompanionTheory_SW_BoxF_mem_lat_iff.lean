-- Prove2me | Theorems.hex_33.hex_3e.Thm_GlobalTheory_CompanionTheory_SW_BoxF_mem_lat_iff
-- name    : GlobalTheory.CompanionTheory.SW.BoxF.mem_lat_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:05:41.70776+00:00
-- url     : https://prove2.me/theorems/333e1517-8130-5b39-b172-28a33257b6c7
-- title:
--   Box F: mem lat iff
-- statement:
--   The Box F construction uses the mem lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicBoxesCompactExhaust.lean#L166-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicBoxesCompactExhaust.lean#L166-L170

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_af.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleLocalGlobalProperties
import Definitions.hex_ef.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficient
import Definitions.hex_fe.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TotallyRealContinuousEmbeddingInfiniteAdeles
import Definitions.hex_36.hex_c6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaust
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BoxF
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E) {n M : ℕ}

theorem GlobalTheory.CompanionTheory.SW.BoxF.mem_lat_iff (N : ℕ) (v : HeightOneSpectrum (𝓞 F)) (Y : Fin n → Fin M → Fv F v ⊗[F] E) :
    (fun a i => (N : Fv F v ⊗[F] E) * Y a i) ∈ latV b v ↔
      ∀ a i k, (N : Fv F v) * (Algebra.TensorProduct.basis (Fv F v) b).repr (Y a i) k ∈
        v.adicCompletionIntegers F := by sorry
