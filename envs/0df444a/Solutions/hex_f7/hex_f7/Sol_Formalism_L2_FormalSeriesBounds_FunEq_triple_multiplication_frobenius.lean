-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.triple_multiplication_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:14:56.05021+00:00
-- url     : https://prove2.me/submissions/ebe2fc4e-e423-478c-8c17-aeab60ebddbb

import Definitions.hex_8a.hex_e6.Def_Formalism_LocalToGlobal_CharacterGerms_PderivTripleMultiplicationMaximal
import Definitions.hex_39.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_IteratePderivTripleMultiplication
import Theorems.hex_eb.hex_d7.Thm_Formalism_L2_FormalSeriesBounds_FunEq_frobX_of
import Theorems.hex_a1.hex_91.Thm_Formalism_L2_FormalSeriesBounds_FunEq_pderiv_triple_multiplication_maximal
import Theorems.hex_ef.hex_3c.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_multiplication_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution (Y : FBChart C V O dd) (k : Fin dd) : FrobX V (m3 Y.B.G V.l k) := by
  exact frobX_of (triple_multiplication_integral Y.B.G Y.intF V.l k) (fun j => pderiv_triple_multiplication_maximal Y k j)
end Formalism.L2.FormalSeriesBounds.FunEq
