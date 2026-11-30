-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.HStarZero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:05:51.10379+00:00
-- url     : https://prove2.me/submissions/6885c4f8-db82-4dd8-b743-687261b5650a

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_f8.hex_06.Thm_Formalism_MainNotions_SumRepresentations_invariants_bot_of_not_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (rb : G H.E N.Om →* GL (Fin R.r) (IsLocalRing.ResidueField (N.O i))) (w : PlE H)
    (hw : w ∉ placesOver H.E (N.l i))
    (hnr : ¬ (((rb (N.gam0 i w) : GL _ _) : Matrix (Fin R.r) (Fin R.r) _).charpoly).IsRoot
      (IsLocalRing.residue (N.O i) (chi1 N i (N.gam0 i w)))) (e : ℤ) :
    At.HStarZero N i w (Formalism.MainNotions.N.twistRep (Formalism.MainNotions.N.glRep rb) (At.chiEpsBar N i e)) ↔
      At.HOneTwoZero N i w (Formalism.MainNotions.N.twistRep (Formalism.MainNotions.N.glRep rb) (At.chiEpsBar N i e)) :=
  ⟨fun h => h.2, fun h => ⟨invariants_bot_of_not_root N rb w hw hnr e, h⟩⟩
end Formalism.MainNotions.SumRepresentations
