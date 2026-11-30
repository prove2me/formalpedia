-- Prove2me | Theorems.hex_0a.hex_d2.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_roundDnM
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_roundDnM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:33.675937+00:00
-- url     : https://prove2.me/theorems/0ad2c115-cdef-5106-8468-1b6012d1b879
-- title:
--   Local Lattice Bases: rnd round Dn M
-- statement:
--   The Local Lattice Bases construction uses the rnd round Dn M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L125-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L125-L154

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_roundDnM (Tf : FormsTied D u) (hL : RDnLocM Tf) (hS : RndStab Tf) : Formalism.MainNotions.product_first_zeroth_parts.RoundDn D u := by sorry
