-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Growth.val_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:14:40.461484+00:00
-- url     : https://prove2.me/submissions/2d9e479f-3208-4484-9821-e40953671c92

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_6d.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteProductMultipliable
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_96.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPowerStatement
import Definitions.hex_37.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAllStatement
import Definitions.hex_cb.hex_ee.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_LocalMassSeries_HermitianRankOneLocalVolumeStatement
import Definitions.hex_23.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensitiesProductConverges
import Theorems.hex_74.hex_25.Thm_GlobalTheory_CompanionTheory_SW_Growth_val_alg
import Theorems.hex_f0.hex_90.Thm_GlobalTheory_CompanionTheory_SW_Growth_val_le_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Growth
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.Growth
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {r : 𝓞 F} (h : r ∉ v.asIdeal) :
    Valued.v ((algebraMap F (Fv F v)) (algebraMap (𝓞 F) F r)) = 1 := by
  refine le_antisymm (val_le_one v r) (not_lt.1 fun h' => h ?_)
  rw [val_alg] at h'
  exact (v.valuation_lt_one_iff_mem r).1 h'
end GlobalTheory.CompanionTheory.SW.Growth
