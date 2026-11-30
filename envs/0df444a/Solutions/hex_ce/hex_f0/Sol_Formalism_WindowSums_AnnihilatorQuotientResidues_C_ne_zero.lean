-- Prove2me | solution 1 for Formalism.WindowSums.AnnihilatorQuotientResidues.C_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:58:45.021271+00:00
-- url     : https://prove2.me/submissions/7434f940-dd00-40ff-a0e9-1505adf7fd44

import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
import Definitions.hex_8c.hex_16.Def_Formalism_WindowSums_AnnihilatorPolynomials_FirstCoefficientBoundHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WindowSums
open PowerSeries
open Formalism.WindowSums.AnnihilatorQuotientResidues
variable {O : Type} [CommRing O]
variable [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.WindowSums.AnnihilatorQuotientResidues
theorem _root_.solution {ℓ : ℕ} (hℓ : Irreducible (ℓ : O)) : (PowerSeries.C (ℓ : O)) ≠ 0 := by
  intro h
  apply hℓ.ne_zero
  simpa using congrArg PowerSeries.constantCoeff h
end Formalism.WindowSums.AnnihilatorQuotientResidues
