-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SplitClassesAll.tbWIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:02:19.602247+00:00
-- url     : https://prove2.me/submissions/43a019e1-745f-462c-947b-4f5f373a9813

import Definitions.hex_a0.hex_e4.Def_Formalism_WachLatticeTwists_SplitClassesAll_HZeroFromWInputsStatement
import Definitions.hex_62.hex_08.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_HZeroFromWFull
import Definitions.hex_c9.hex_2a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_TheoremNFiveTopSplitTb
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
import Definitions.hex_ff.hex_0b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_FreeMembershipHeightOne
import Definitions.hex_0d.hex_c9.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_Imports
import Definitions.hex_de.hex_9b.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_WFromFirstPredicates
import Theorems.hex_aa.hex_5f.Thm_Formalism_RepresentationBoundsCohomology_SplitClassesAll_tbWFull
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Matrix Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JW Polynomial
open scoped TensorProduct
namespace Formalism.RepresentationBoundsCohomology.SplitClassesAll
theorem _root_.solution : StatTBWIn := by
  intro ℓ _ D u w s m e d U hIn
  apply hIn
  intro R r L En M0 h0 W A Y' F hX hA hY1 hY2 hHT X infm infX K T φ ψ hd hin hLES hT5 hCR
    hK hTI hT4 hT3 htf Gs _ _ _ M _ _ _ _ _ _ MB _ _ _ _ _ aM aB Fj Hs γs lg ε iGe iB Os _ _ cupL embB
    hlg hadd hH hgen hγ hsq hcup hpin hLa hRV _ _ _ _ exQ Hfs δ hexQ hcompat hspan hdim hLu hcorF hcr
    hC hL hdR hH2 hu hw hs hm
  subst hu hw hs hm
  exact tbWFull ℓ R r L En M0 h0 W U A Y' F hX hA hY1 hY2 hHT e d D X infm infX K T φ ψ hd hin hLES hT5 hCR
    hK hTI hT4 hT3 htf Gs M MB aM aB Fj Hs γs lg ε iGe iB Os cupL embB
    hlg hadd hH hgen hγ hsq hcup hpin hLa hRV exQ Hfs δ hexQ hcompat hspan hdim hLu hcorF hcr
    hC hL hdR hH2
end Formalism.RepresentationBoundsCohomology.SplitClassesAll
