-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.opn_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:55:21.352544+00:00
-- url     : https://prove2.me/submissions/5d41ea5e-6d6f-4b6f-906a-87152bc1f31e

import Definitions.hex_7b.hex_a3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPPf
import Definitions.hex_7a.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
theorem _root_.solution {X : Scheme.{0}} (U : X.Opens) : Mono (opn U).hom := by
  change Mono (sch.map U.ι)
  have h : ∀ n, Mono ((sch.map U.ι).app n) := by
    intro n
    have : ∀ V, Mono (((sch.map U.ι).app n).app V) := by
      intro V
      rw [mono_iff_injective]
      intro f g h
      change f ≫ U.ι = g ≫ U.ι at h
      exact (cancel_mono U.ι).1 h
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
