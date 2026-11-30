-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.RankBounds.u2rank_of_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:35:04.505202+00:00
-- url     : https://prove2.me/submissions/e710ab3e-ec34-4135-aced-854535726cda

import Definitions.hex_f3.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingAll
import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_c5.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankInverseBounds
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankLinkProof
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_41.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankBounds
import Theorems.hex_1d.hex_46.Thm_Formalism_MainNotions_N_Ln34_RankBounds_u2rank_local
import Theorems.hex_c2.hex_37.Thm_Formalism_MainNotions_N_Ln34_RankBounds_lcq_finite
import Theorems.hex_81.hex_70.Thm_Formalism_MainNotions_N_Ln34_GenPf_isDVR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.RankBounds
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
open scoped Classical
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.N.Ln34.RankBounds
theorem _root_.solution (hR : Formalism.MainNotions.N.Ln34.SecondRingHypothesis) : Formalism.MainNotions.N.Ln34.SecondRankHypothesis := by
  intro D HW F Cm CA CB CK hA hML l _ hl K LL hG π' E hπ T h' hh' hc hj c
  haveI : IsDiscreteValuationRing ↥(OL LL) := GenPf.isDVR (D.loc l) LL
  exact u2rank_local (W := (HW l).W K 1 LL hG) (T := T) (π' := π') (c := c)
    (Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG) (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' (MK l K h')
    (hML l hl K LL hG π' E hπ h' hh' T hc hj c)
    (hR D HW F Cm CA CB CK hA l hl K LL hG π' E hπ h' hh' c)
    (lcq_finite D HW F Cm hA.1 l hl K LL hG π' E hπ T hc c)
end Formalism.MainNotions.N.Ln34.RankBounds
