-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.incl_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:18:11.486835+00:00
-- url     : https://prove2.me/submissions/908ba375-449b-4c85-90dd-ce35760c9107

import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_52.hex_93.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HadamardUnitDiagonalDetLeOne
import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
theorem _root_.solution (n : ℕ) : Function.Injective (incl (E := E) n) := by
  intro a b h
  funext i
  exact RingOfIntegers.coe_injective (congrFun h i)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
