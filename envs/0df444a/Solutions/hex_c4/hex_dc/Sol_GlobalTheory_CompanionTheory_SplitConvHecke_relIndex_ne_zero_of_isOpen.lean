-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitConvHecke.relIndex_ne_zero_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:16.254286+00:00
-- url     : https://prove2.me/submissions/231ea6b4-ee66-435a-8b20-d21ed943af57

import Definitions.hex_0d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistBijective
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_03.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexNeZeroOfIsOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT GlobalTheory.CompanionTheory.SplitConvTw
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitConvHecke
namespace GlobalTheory.CompanionTheory.SplitConvHecke
theorem _root_.solution {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (K L : Subgroup H) (hL : IsOpen (L : Set H)) (hK : IsCompact (K : Set H)) :
    L.relIndex K ≠ 0 := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hop : IsOpen ((L.subgroupOf K : Subgroup K) : Set K) :=
    hL.preimage continuous_subtype_val
  haveI : Finite (K ⧸ L.subgroupOf K) := Subgroup.quotient_finite_of_isOpen _ hop
  exact Subgroup.index_ne_zero_of_finite
end GlobalTheory.CompanionTheory.SplitConvHecke
