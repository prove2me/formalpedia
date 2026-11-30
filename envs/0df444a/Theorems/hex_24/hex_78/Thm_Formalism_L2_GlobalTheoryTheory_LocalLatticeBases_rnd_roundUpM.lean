-- Prove2me | Theorems.hex_24.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_roundUpM
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_roundUpM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:36.00861+00:00
-- url     : https://prove2.me/theorems/2478f374-9636-568e-8ac9-73ffdba8f00e
-- title:
--   Local Lattice Bases: rnd round Up M
-- statement:
--   The Local Lattice Bases construction uses the rnd round Up M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L93-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L93-L121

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_roundUpM (Tf : FormsTied D u) (hL : RUpLocM Tf) (hS : RndStab Tf) : Formalism.MainNotions.product_first_zeroth_parts.RoundUp D u := by sorry
