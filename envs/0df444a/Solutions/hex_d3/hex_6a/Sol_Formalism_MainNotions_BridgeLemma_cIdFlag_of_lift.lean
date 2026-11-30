-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cIdFlag_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:53:08.593773+00:00
-- url     : https://prove2.me/submissions/17d24640-9b5d-438a-8c2e-aa6a577d99ef

import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
import Definitions.hex_52.hex_b0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdScal
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdUnit
import Definitions.hex_0f.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdRoot
import Definitions.hex_88.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfLift
import Theorems.hex_ac.hex_c6.Thm_Formalism_MainNotions_BridgeLemma_cIdFlag_of_steps
import Theorems.hex_51.hex_09.Thm_Formalism_MainNotions_BridgeLemma_id_cong
import Theorems.hex_cd.hex_80.Thm_Formalism_MainNotions_BridgeLemma_id_over
import Theorems.hex_a8.hex_60.Thm_Formalism_MainNotions_BridgeLemma_id_root
import Theorems.hex_a5.hex_7c.Thm_Formalism_MainNotions_BridgeLemma_id_scal
import Theorems.hex_a9.hex_ee.Thm_Formalism_MainNotions_BridgeLemma_id_unit
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (X : TermTie D) (hL : UnitriangularFrameLift D)
    (hTg : ∀ u : D.what₂.Word, (D.mem u).A.T ≠ D.host.g 0 ∧ (D.mem u).A.T ≠ D.host.g 1) : UnitaryVolumeMass.cIdFlag D X :=
  cIdFlag_of_steps id_scal id_unit id_cong id_root id_over X hL hTg
end Formalism.MainNotions.BridgeLemma
