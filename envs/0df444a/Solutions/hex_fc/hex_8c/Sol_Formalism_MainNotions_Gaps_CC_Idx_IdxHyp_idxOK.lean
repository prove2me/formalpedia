-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Idx.IdxHyp.idxOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:54:05.482187+00:00
-- url     : https://prove2.me/submissions/3254c3b9-0e2c-43cd-835a-f8ebde1f207c

import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx
import Theorems.hex_6c.hex_a9.Thm_Formalism_MainNotions_Gaps_CC_Idx_IdxHyp_U_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Idx
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {k : ℕ} (P : Par F E k)
variable {P} {f : ℕ}
namespace Formalism.MainNotions.Gaps.CC.Idx
namespace IdxHyp
theorem _root_.solution (h : IdxHyp P f) : IdxOK P f := fun S => ⟨h.U_le S, h.relIndex S⟩
end IdxHyp
end Formalism.MainNotions.Gaps.CC.Idx
