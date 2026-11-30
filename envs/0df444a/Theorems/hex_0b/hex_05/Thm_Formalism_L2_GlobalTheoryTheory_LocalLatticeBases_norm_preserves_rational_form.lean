-- Prove2me | Theorems.hex_0b.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_norm_preserves_rational_form
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.norm_preserves_rational_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:23:00.360052+00:00
-- url     : https://prove2.me/theorems/0b057b8c-32ab-592b-9e33-2bf3b6fcd97c
-- title:
--   Local Lattice Bases: norm preserves rational form
-- statement:
--   The Local Lattice Bases construction uses the norm preserves rational form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ExistsIntegerSmulMemOfSpanTop.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ExistsIntegerSmulMemOfSpanTop.lean#L18-L34

import Definitions.hex_17.hex_91.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
import Definitions.hex_34.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedMaxSlopeLe
import Definitions.hex_34.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ClearDenominatorsLattice
import Definitions.hex_76.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ExistsIntegerSmulMemOfSpanTop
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField Matrix
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.norm_preserves_rational_form (v : (D.mem u).A.vT) (x : ((D.fm u).lat 0).V) :
    ∃ y, (D.fm u).emb 0 y = (D.mem u).A.Nm v ((D.fm u).emb 0 x) := by sorry
