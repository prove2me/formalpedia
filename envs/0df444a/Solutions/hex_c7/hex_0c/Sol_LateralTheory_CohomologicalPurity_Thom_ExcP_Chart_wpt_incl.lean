-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.wpt_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:55:06.631127+00:00
-- url     : https://prove2.me/submissions/f0b50da6-a05d-4778-9f21-9eda3093c22a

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
theorem _root_.solution {d : ℕ} {X : Scheme.{0}} (v : WVec d X) : Wpt v ≫ Wincl d = Pj.pt v.1 := rfl
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
