-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BoxF.exists_intT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:17:23.608127+00:00
-- url     : https://prove2.me/submissions/125bcdb5-1faa-4dd3-a90c-8400a087c564

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_af.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleLocalGlobalProperties
import Definitions.hex_ef.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficient
import Definitions.hex_fe.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TotallyRealContinuousEmbeddingInfiniteAdeles
import Definitions.hex_36.hex_c6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaust
import Theorems.hex_7f.hex_c0.Thm_GlobalTheory_CompanionTheory_SW_BoxF_exists_nat_Af
import Theorems.hex_1f.hex_62.Thm_GlobalTheory_CompanionTheory_SW_BoxF_intS_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
namespace GlobalTheory.CompanionTheory.SW.BoxF
theorem _root_.solution (X : Fin n → Fin M → AF F ⊗[F] E) : ∃ N : ℕ, 0 < N ∧ X ∈ intT b N := by
  choose f hf0 hf using fun p : Fin n × Fin M × Fin d =>
    exists_nat_Af (F := F) (sndA F ((Algebra.TensorProduct.basis (AF F) b).repr (X p.1 p.2.1) p.2.2))
  refine ⟨∏ p, f p, Finset.prod_pos fun p _ => hf0 p, fun a i k => ?_⟩
  exact intS_mono (Finset.dvd_prod_of_mem f (Finset.mem_univ (a, i, k))) (hf (a, i, k))
end GlobalTheory.CompanionTheory.SW.BoxF
