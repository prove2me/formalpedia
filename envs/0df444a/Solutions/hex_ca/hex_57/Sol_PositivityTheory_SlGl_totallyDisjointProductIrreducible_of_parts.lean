-- Prove2me | solution 1 for PositivityTheory.SlGl.totallyDisjointProductIrreducible_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T08:40:42.599338+00:00
-- url     : https://prove2.me/submissions/fec07783-d00f-43a1-9f1f-15ba7ec067ab

import Definitions.hex_9d.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TotallyDisjointProductIrreducibleOfPolynomialRin
import Definitions.hex_96.hex_bf.Def_Development_WeilBound_CoreStatements_TotallyDisjointProducts_SLGLProductIrreducibility_TdpFill
import Theorems.hex_05.hex_be.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__totallyDisjointProductIrreducible_of_parts_6f9d3e51fa2f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.SlGl
theorem _root_.solution :
    GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.SegmentRepresentation →
      GlobalTheory.Published.GrothendieckRingPolynomial → GlobalTheory.Published.TotallyDisjointProductIrreducible :=
  GlobalTheory.CompanionTheory.Hypotheses₂.totallyDisjointProductIrreducible_of_parts
end PositivityTheory.SlGl
