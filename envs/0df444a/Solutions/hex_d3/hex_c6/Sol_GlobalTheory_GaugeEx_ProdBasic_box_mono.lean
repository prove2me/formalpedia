-- Prove2me | solution 1 for GlobalTheory.GaugeEx.ProdBasic.box_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:55:22.582109+00:00
-- url     : https://prove2.me/submissions/4f31c4b5-7d5e-45b8-b5f5-5859b9b428f4

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponents
import Definitions.hex_5b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductIntegralPureTensorEqProdStatement
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTupleMeasureExtOfPureTensorIntegralsStatement
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureBasicProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.ProdBasic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E) {n M : ℕ}
namespace GlobalTheory.GaugeEx.ProdBasic
theorem _root_.solution {S T : Finset (HeightOneSpectrum (𝓞 F))} (h : S ⊆ T) :
    box (n := n) (M := M) b S ⊆ box b T := fun _ hX v hv => hX v fun hs => hv (h hs)
end GlobalTheory.GaugeEx.ProdBasic
