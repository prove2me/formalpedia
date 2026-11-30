-- Prove2me | solution 1 for GlobalTheory.GaugeEx.GramPair.sigR_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:19:28.725066+00:00
-- url     : https://prove2.me/submissions/17dc3df5-bc1c-414e-8d84-deb2671aca41

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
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
open scoped TensorProduct NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.GramPair
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (R : Type) [CommRing R] [Algebra F R]
omit [NumberField F] [NumberField E]
namespace GlobalTheory.GaugeEx.GramPair
theorem _root_.solution (r : R) : sigR R σ (algebraMap R (R ⊗[F] E) r) = algebraMap R (R ⊗[F] E) r := by
  show r ⊗ₜ[F] σ 1 = r ⊗ₜ[F] 1
  rw [map_one]
end GlobalTheory.GaugeEx.GramPair
