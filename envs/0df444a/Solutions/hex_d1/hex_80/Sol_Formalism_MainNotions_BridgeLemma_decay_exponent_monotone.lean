-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.decay_exponent_monotone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:18:38.565207+00:00
-- url     : https://prove2.me/submissions/0ed53bdb-8bba-4a7c-b59a-9528f5ae9667

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {h : ℝ} (hh : 0 ≤ h) (q : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Formalism.HermitianLatticeCounting.S7.decExp h q s ≤ Formalism.HermitianLatticeCounting.S7.decExp h q t := by
  unfold Formalism.HermitianLatticeCounting.S7.decExp
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply min_le_min
  · exact pow_le_pow_left₀ hs hst 2
  · exact div_le_div_of_nonneg_right hst (Real.sqrt_nonneg _)
end Formalism.MainNotions.BridgeLemma
