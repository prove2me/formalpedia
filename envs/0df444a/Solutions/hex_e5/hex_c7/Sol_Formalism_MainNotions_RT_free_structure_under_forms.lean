-- Prove2me | solution 1 for Formalism.MainNotions.RT.free_structure_under_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:03:40.594931+00:00
-- url     : https://prove2.me/submissions/371fc628-ef12-41bd-9545-1d0fb810b6e4

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_4c.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_LemmaBSecondBranchOfLength
import Theorems.hex_68.hex_25.Thm_Formalism_MainNotions_RT_freeT_of_model
import Theorems.hex_36.hex_76.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_free_rank_model_of_split
import Theorems.hex_34.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_splitAtT_of_tied


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Classical
namespace Formalism.MainNotions.RT
theorem _root_.solution (D : D7) (u : D.what₂.Word) : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.FormsCompatible D u ∧ product_first_zeroth_parts.admS D u → Nonempty (product_first_zeroth_parts.FreeT D u) := by
  rintro ⟨⟨Tf, -⟩, hA⟩
  obtain ⟨M⟩ := Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.free_rank_model_of_split Tf hA (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.splitAtT_of_tied Tf.atT)
  exact freeT_of_model M
end Formalism.MainNotions.RT
