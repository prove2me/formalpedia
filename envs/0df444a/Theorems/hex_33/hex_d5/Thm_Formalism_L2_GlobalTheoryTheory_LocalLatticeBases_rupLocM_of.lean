-- Prove2me | Theorems.hex_33.hex_d5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rupLocM_of
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rupLocM_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:35.913081+00:00
-- url     : https://prove2.me/theorems/33d5fd41-ac3d-5e12-ab35-ac2d92ca10f6
-- title:
--   Local Lattice Bases: rup Loc M of
-- statement:
--   The Local Lattice Bases construction uses the rup Loc M of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L78-L82

import Definitions.hex_a6.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RndLinkAdmTOf
import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rupLocM_of (Tf : FormsTied D u) (h : RUpLoc Tf) : RUpLocM Tf := by sorry
