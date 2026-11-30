-- Prove2me | solution 1 for Formalism.ExponentWindows.linExt_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:05:24.495845+00:00
-- url     : https://prove2.me/submissions/47a43ff0-889c-41ea-8fa6-2f66d72e4e36

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_a0.hex_5c.Thm_Formalism_ExponentWindows_linExt_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (g : (Fin r → O) →ₗ[O] O) (v : Fin r → O) : linExt g (cst v) = C (g v) := by
  rw [linExt_apply]
  simp_rw [cst, ← map_mul, ← map_sum]
  congr 1
  have key : ∀ i, v i * g (Pi.single i 1) = g (v i • Pi.single i 1) := fun i => by
    rw [LinearMap.map_smul, smul_eq_mul]
  simp_rw [key, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]
end Formalism.ExponentWindows
