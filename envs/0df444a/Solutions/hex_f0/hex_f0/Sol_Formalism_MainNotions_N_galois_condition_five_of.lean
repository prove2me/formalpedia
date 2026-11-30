-- Prove2me | solution 1 for Formalism.MainNotions.N.galois_condition_five_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:53:20.352081+00:00
-- url     : https://prove2.me/submissions/f04d4571-d2d2-4e90-9ad0-fb5a830ebded

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open NumberField IsDedekindDomain
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (h32 : Formalism.MainNotions.SumRepresentations.ConclusionG5 D) (hg : Formalism.MainNotions.N.HG D.nd D.naut i) (hr : Formalism.MainNotions.N.GoodR D.nd i r) :
    Formalism.MainNotions.TruncatedSeriesCountingIdentities.admG5 (D := D) i r := by
  intro w hw
  obtain ⟨ha, hb, -⟩ := h32 i hg r hr w hw (D.nd.SQ_l i w hw)
  exact ⟨ha, fun hk hS _ => hb hk hS⟩
end Formalism.MainNotions.N
