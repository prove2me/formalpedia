-- Prove2me | solution 1 for Formalism.WindowSums.AnnihilatorQuotientResidues.residue_map_p1_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:07:26.090475+00:00
-- url     : https://prove2.me/submissions/9871c300-770c-4495-9324-0adf76f6572b

import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
import Definitions.hex_8c.hex_16.Def_Formalism_WindowSums_AnnihilatorPolynomials_FirstCoefficientBoundHolds
import Theorems.hex_69.hex_8d.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_mk_self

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
namespace Formalism.WindowSums.AnnihilatorQuotientResidues
theorem _root_.solution (ℓ : ℕ) (ε u : PowerSeries O) :
    PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(ℓ : O)})) (p1 ℓ ε u) =
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(ℓ : O)})) u * PowerSeries.X ^ ℓ := by
  rw [p1, map_add, map_mul, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, mk_self,
    map_zero, zero_mul, zero_add]
end Formalism.WindowSums.AnnihilatorQuotientResidues
