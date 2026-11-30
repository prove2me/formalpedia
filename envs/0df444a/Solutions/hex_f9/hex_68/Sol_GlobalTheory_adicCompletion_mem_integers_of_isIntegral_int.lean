-- Prove2me | solution 1 for GlobalTheory.adicCompletion_mem_integers_of_isIntegral_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:57:06.024094+00:00
-- url     : https://prove2.me/submissions/6e6d79c0-4714-4a59-9a72-7eac72a015a0

import Mathlib
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_91.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplittingFstMemIntegers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {y : v.adicCompletion F} (hy : IsIntegral ℤ y) :
    y ∈ v.adicCompletionIntegers F := by
  let O := v.adicCompletionIntegers F
  have hint : (Valued.v : Valuation (v.adicCompletion F) _).Integers O :=
    Valuation.integer.integers _
  have hy' : IsIntegral O y := hy.tower_top
  exact hint.mem_of_integral hy'
end GlobalTheory
