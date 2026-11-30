-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BlockHodgeTateJumps.closed_of_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:07:27.733609+00:00
-- url     : https://prove2.me/submissions/2165f7e1-8b85-4b6f-9756-e4af937d7a3a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_35.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockHodgeTateJumps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockHodgeTateJumps
namespace GlobalTheory.IndefiniteRowSideFullHecke.BlockHodgeTateJumps
theorem _root_.solution (h : ∀ D : D7, BlockJumps_at D) (𝒞 : FamClass) : BlockJumpsClosed 𝒞 :=
  ⟨1, one_pos, fun _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩,
    fun _ _ _ _ => ⟨0, fun _ _ _ => h _⟩⟩⟩
end GlobalTheory.IndefiniteRowSideFullHecke.BlockHodgeTateJumps
