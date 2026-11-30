-- Prove2me | solution 1 for Formalism.MainNotions.RadialRuleConsequences.projector_bound_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:40:57.205046+00:00
-- url     : https://prove2.me/submissions/517c95a4-a605-4cd6-9623-5dd9a897108d

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Polynomial
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRuleConsequences
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.RadialRuleConsequences
theorem _root_.solution (D : Formalism.BasicNotions.D7) {C0 C0' CA CA' : ℝ} (h1 : C0 ≤ C0') (h2 : CA ≤ CA') (H : Conclusion2 D C0 CA) :
    Conclusion2 D C0' CA' := by
  intro k0 hk L μsec I N A p F0 χ w hS hN hA hF0 hp
  refine H k0 hk L μsec I N A p F0 χ w hS hN ?_ hF0 ?_
  · refine le_trans ?_ hA
    gcongr
  · refine le_trans ?_ hp
    gcongr
end Formalism.MainNotions.RadialRuleConsequences
