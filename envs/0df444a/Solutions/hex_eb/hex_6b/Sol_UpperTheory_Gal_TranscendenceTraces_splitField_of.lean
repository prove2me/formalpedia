-- Prove2me | solution 1 for UpperTheory.Gal.TranscendenceTraces.splitField_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:38:49.3303+00:00
-- url     : https://prove2.me/submissions/e72106d1-0bf7-4d1f-890d-78aea4ef79aa

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_73.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SplittingFieldConstruction
import Definitions.hex_1f.hex_00.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PSplitField
import Theorems.hex_41.hex_5b.Thm_UpperTheory_Reformulated_B_SplittingFieldConstruction_splitField_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces
namespace UpperTheory.Gal.TranscendenceTraces
theorem _root_.solution :
    SplitField :=
  _root_.UpperTheory.Reformulated.B.SplittingFieldConstruction.splitField_of
end UpperTheory.Gal.TranscendenceTraces
