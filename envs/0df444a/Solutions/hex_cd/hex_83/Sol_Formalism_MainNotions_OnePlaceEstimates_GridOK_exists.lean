-- Prove2me | solution 1 for Formalism.MainNotions.OnePlaceEstimates.GridOK.exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:36:52.51208+00:00
-- url     : https://prove2.me/submissions/2aa9a28e-e359-4f6c-92e2-f61a571c0c07

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Filter Topology NumberField
open scoped ContDiff ComplexOrder nonZeroDivisors
open Formalism Formalism.MainNotions Formalism.MainNotions.OnePlaceEstimates
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
namespace Formalism.MainNotions.OnePlaceEstimates
namespace GridOK
theorem _root_.solution {D : D7} {k0 : ℕ} (X : GramWordSpace.Dat D k0)
    (h : ∀ v, 30 * ((D.R.rS : ℝ) + 1) ^ 2 + 2 ≤ X.b v - X.a v) : ∃ y0, GridOK X y0 := by
  exact ⟨fun v => X.a v + 2, fun v => ⟨le_refl _, by have := h v; linarith⟩⟩
end GridOK
end Formalism.MainNotions.OnePlaceEstimates
