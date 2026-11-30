-- Prove2me | solution 1 for GlobalTheory.RowTie.split_theta_correspondence_of_local_pairings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:17:50.969317+00:00
-- url     : https://prove2.me/submissions/6af18c55-e9e9-4ef4-befa-3b6953477701

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_7b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitLiftOfPairLift
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitThetaCorrespondenceOfLocalPairings
import Theorems.hex_d9.hex_ca.Thm_GlobalTheory_RowTie_splitLift_of_pairLift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
open GlobalTheory GlobalTheory.RowTie
namespace GlobalTheory.RowTie
theorem _root_.solution : ∀ D : D7, (∀ i, PairLift D.nd D.naut i) → Formalism.MainNotions.SumRepresentations.adm3 D := by
  intro D h i σ P hθ w hw
  exact GlobalTheory.RowTie.splitLift_of_pairLift _ _ _ D.nd D.naut i (h i) σ P hθ w hw
end GlobalTheory.RowTie
