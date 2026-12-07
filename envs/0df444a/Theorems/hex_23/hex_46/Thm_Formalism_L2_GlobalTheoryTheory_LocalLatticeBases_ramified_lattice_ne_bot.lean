-- Prove2me | Theorems.hex_23.hex_46.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_lattice_ne_bot
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_lattice_ne_bot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T20:45:53.07716+00:00
-- url     : https://prove2.me/theorems/2346d0fc-2788-5011-bcd0-d93d9ba69821
-- title:
--   Local Lattice Bases: ramified lattice ne bot
-- statement:
--   The Local Lattice Bases construction uses the ramified lattice ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ExistsIntegerSmulMemOfSpanTop.lean#L114-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ExistsIntegerSmulMemOfSpanTop.lean#L114-L124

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_lattice_ne_bot (h : (D.mem u).A.Mram ≠ ⊥) : (D.fm u).ramL ≠ ⊥ := by sorry
