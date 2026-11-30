-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.isClosed_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:35:38.078257+00:00
-- url     : https://prove2.me/submissions/eae72b9e-61a9-443a-83f6-5309f0f931f6

import Definitions.hex_37.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_DoubleTransferAlt
import Definitions.hex_31.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsClosedRank
import Definitions.hex_24.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Pieces
import Definitions.hex_f4.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsPretransitiveActO
import Theorems.hex_d1.hex_ca.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_span_top_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
theorem _root_.solution (hO : OrbClosed k) {r : ℕ} {S : Subalgebra k (Matrix (Fin N) (Fin N) k)} (hS : CR S)
    {b : Fin r → Matrix (Fin N) (Fin N) k} (hb : S.toSubmodule = Submodule.span k (Set.range b)) :
    IsClosed (Orb b) := by
  letI : CommRing S := cr_commRing hS
  haveI : IsReduced S := hS.2
  exact hO N r S hS.2 _ (span_top_of hb) S.val
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
