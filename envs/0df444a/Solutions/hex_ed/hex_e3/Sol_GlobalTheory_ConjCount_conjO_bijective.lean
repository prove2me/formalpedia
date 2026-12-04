-- Prove2me | solution 1 for GlobalTheory.ConjCount.conjO_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:36:25.793471+00:00
-- url     : https://prove2.me/submissions/59943ebe-cf55-4082-9893-c8d4fdcbf276

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_40.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticMapUniformizationLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.ConjCount
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ConjCount
theorem _root_.solution (σ : E →ₐ[F] E) : Function.Bijective (conjO σ) :=
  (RingOfIntegers.mapRingEquiv
    (AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ)).toRingEquiv).bijective
end GlobalTheory.ConjCount
