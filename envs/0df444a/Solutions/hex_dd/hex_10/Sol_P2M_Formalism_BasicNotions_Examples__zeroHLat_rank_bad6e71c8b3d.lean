-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__zeroHLat_rank_bad6e71c8b3d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:47:54.198575+00:00
-- url     : https://prove2.me/submissions/397c894f-6590-492e-ac5d-ea42c3b27155

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField
variable (Tau : Type) [Fintype Tau]
variable (T : ℕ) [hT : Fact T.Prime]
variable (K : Type) [Field K] [NumberField K] [StarRing K]
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution : (zeroHLat K).rank = 0 := by
  have : Subsingleton (Submodule.span K ((zeroHLat K).L : Set (zeroHLat K).V)) :=
    ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
  exact Module.finrank_zero_of_subsingleton
end Formalism.BasicNotions.Examples₂
