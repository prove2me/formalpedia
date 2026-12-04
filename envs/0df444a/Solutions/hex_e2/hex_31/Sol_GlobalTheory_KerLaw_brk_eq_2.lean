-- Prove2me | solution 2 for GlobalTheory.KerLaw.brk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:18:55.304481+00:00
-- url     : https://prove2.me/submissions/78d06c5f-c979-4911-9eb6-97602c75e5e6

import Mathlib
import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
import Definitions.hex_59.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRepsEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.ThetaInter
noncomputable section
open GlobalTheory GlobalTheory.KerLaw
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ}
namespace GlobalTheory.KerLaw
theorem _root_.solution (y t : V) : brk H y t = chi H t y := by
  unfold brk chi
  congr 1
  ring
end GlobalTheory.KerLaw
