-- Prove2me | Theorems.hex_04.hex_66.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_max_slope_mono
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.max_slope_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:22:42.093353+00:00
-- url     : https://prove2.me/theorems/0466df76-5c4b-5af7-9413-00bbc6c23236
-- title:
--   Local Lattice Bases: max slope mono
-- statement:
--   The Local Lattice Bases construction uses the max slope mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedMaxSlopeLe.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedMaxSlopeLe.lean#L10-L24

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_34.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedMaxSlopeLe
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
open Formalism.BasicNotions

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.max_slope_mono {R V E : Type} [Ring R] [AddCommGroup V] [Module R V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ρ : V →+ E) (L N : Submodule R V)
    (hL : Formalism.HN.IsLat ρ L) (hNL : N ≤ L) (hN : N ≠ ⊥) :
    Formalism.HN.muMax ρ N ≤ Formalism.HN.muMax ρ L := by sorry
