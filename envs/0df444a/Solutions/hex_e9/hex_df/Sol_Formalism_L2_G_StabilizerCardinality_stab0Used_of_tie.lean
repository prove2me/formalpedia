-- Prove2me | solution 1 for Formalism.L2.G.StabilizerCardinality.stab0Used_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:09:10.417764+00:00
-- url     : https://prove2.me/submissions/ce4522e5-1e68-486b-9c41-5e527597335f

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
import Theorems.hex_85.hex_fc.Thm_Formalism_L2_G_StabilizerCardinality_card_stab0_mem
import Theorems.hex_95.hex_19.Thm_Formalism_L2_G_StabilizerCardinality_card_stabiliser_reference_tuple
import Theorems.hex_51.hex_a3.Thm_Formalism_L2_G_StabilizerCardinality_card_stab0_of_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.StabilizerCardinality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.G.StabilizerCardinality
theorem _root_.solution (D : D7) (lev : LevelData D) (hT : TwStab0Tie D) : Stab0Used D := by
  refine ⟨card_stab0_mem D lev, fun u μ hU c => ?_⟩
  by_cases h0 : μ = D.what₂.mu0
  · subst h0
    exact card_stabiliser_reference_tuple D lev u c
  · obtain ⟨e, s⟩ := hT u μ hU h0
    exact card_stab0_of_equiv D lev u μ e s c
end Formalism.L2.G.StabilizerCardinality
