-- Prove2me | solution 1 for Formalism.L2.G.StabilizerCardinality.stabiliser_trivial_of_tied_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:03:26.003724+00:00
-- url     : https://prove2.me/submissions/055b5a92-cd2b-4554-9e28-b0595bcf341e

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
import Theorems.hex_85.hex_fc.Thm_Formalism_L2_G_StabilizerCardinality_card_stab0_mem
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
theorem _root_.solution (D : D7) (lev : LevelData D)
    {inQ : D.what₂.Tup → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.host.F) → Prop}
    (T : Formalism.L2.Herm.TwChTied D inQ) : Formalism.MainNotions.OrbitPlaces.Stab0 D :=
  ⟨card_stab0_mem D lev, fun u μ _ c => card_stab0_of_equiv D lev u μ (T.eCls0 u μ) (fun c => ⟨T.eStab0 u μ c⟩) c⟩
end Formalism.L2.G.StabilizerCardinality
