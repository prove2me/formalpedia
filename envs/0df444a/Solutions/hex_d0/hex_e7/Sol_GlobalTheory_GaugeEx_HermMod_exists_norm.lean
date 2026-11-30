-- Prove2me | solution 1 for GlobalTheory.GaugeEx.HermMod.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:58:45.364242+00:00
-- url     : https://prove2.me/submissions/de7a16fb-41b5-4fa2-8c65-27b3137d35af

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_28.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusTensorEqModulusNorm
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarMeasureGramGL2ActionTensor
import Theorems.hex_cd.hex_d7.Thm_GlobalTheory_GaugeEx_HermMod_sigR_sigR
import Theorems.hex_40.hex_7c.Thm_GlobalTheory_GaugeEx_HermMod_half_trace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.HermMod
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E}
variable (R : Type) [CommRing R] [Algebra F R]
namespace GlobalTheory.GaugeEx.HermMod
theorem _root_.solution (h : IsCMExt F E σ) (z : R ⊗[F] E) :
    ∃ k : R, algebraMap R (R ⊗[F] E) k = z * sigR R σ z :=
  ⟨_, half_trace R h (by rw [map_mul, sigR_sigR R h, mul_comm])⟩
end GlobalTheory.GaugeEx.HermMod
