-- Prove2me | solution 1 for GlobalTheory.SchurExtCpt.coe_gEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:34:57.683511+00:00
-- url     : https://prove2.me/submissions/99a0add8-a267-481d-8f5a-a81ef21ea174

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_eb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionCompactSupportModuloUnipotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExtCpt
open Matrix
variable {E : Type} [Field E] [NumberField E] {m r : ℕ}
namespace GlobalTheory.SchurExtCpt
theorem _root_.solution (a : GA E (m + 1)) (d : GA E (r + 1)) (Y : Matrix (Fin (r + 1)) (Fin (m + 1)) (Ad E)) :
    ((gEl a d Y : GA E (m + r + 1 + 1)) : Matrix _ _ (Ad E)) =
      unblk (fromBlocks (a : Matrix (Fin (m + 1)) (Fin (m + 1)) (Ad E)) 0 ((d : Matrix (Fin (r + 1)) (Fin (r + 1)) (Ad E)) * Y) d) := rfl
end GlobalTheory.SchurExtCpt
