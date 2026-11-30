-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.prodAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:51:51.72071+00:00
-- url     : https://prove2.me/submissions/ea6d9818-ac97-4bd5-8bcf-5cbdc844f3db

import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
import Theorems.hex_1a.hex_72.Thm_Formalism_MainNotions_ColumnSystems_Pf_fock_prod_disj
import Theorems.hex_32.hex_20.Thm_Formalism_MainNotions_ColumnSystems_Pf_segVars_disj
import Theorems.hex_6d.hex_8c.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioBlock_supported

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (C0 CE1 CE2 : ℝ) : ProdAt C0 CE1 CE2 := by
  intro X K _ hseg β β' s s'
  unfold symFam
  exact fock_prod_disj (segVars X) (segVars_disj X) Finset.univ _ _
    (fun j => ioBlock_supported K C0 CE1 CE2 X j (β j) (s j))
    (fun j => ioBlock_supported K C0 CE1 CE2 X j (β' j) (s' j))
end Formalism.MainNotions.ColumnSystems.Pf
