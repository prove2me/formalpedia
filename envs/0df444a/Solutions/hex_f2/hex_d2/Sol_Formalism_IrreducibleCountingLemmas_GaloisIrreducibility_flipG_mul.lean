-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.flipG_mul
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T09:06:10.872825+00:00
-- url     : https://prove2.me/submissions/1fc0aa9b-29c0-4194-a5fe-aa35321aea12

import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_97.hex_27.Def_Lemmata_TwistedIdempotents_TwistedIdem
import Definitions.hex_ec.hex_24.Def_Formalism_PadicSubsetSums_StableGradedCounts_MemBesselSetZeroIffUpperTriangular
import Theorems.hex_40.hex_5d.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_flipG_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
variable {K : Type} [Field K] {N : ℕ}
namespace Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
theorem _root_.solution (x y : GL (Fin N) K) : flipG (x * y) = flipG y * flipG x := by
  apply Units.ext
  rw [Units.val_mul, flipG_val, flipG_val, flipG_val, Units.val_mul, flipM_mul]
end Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
