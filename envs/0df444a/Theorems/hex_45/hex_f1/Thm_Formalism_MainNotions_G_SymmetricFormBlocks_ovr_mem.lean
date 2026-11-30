-- Prove2me | Theorems.hex_45.hex_f1.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_ovr_mem
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.ovr_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:09:48.095796+00:00
-- url     : https://prove2.me/theorems/45f16d21-1907-59bf-a687-1aed5d34adb2
-- title:
--   Symmetric Form Blocks: ovr mem
-- statement:
--   The Symmetric Form Blocks construction uses the ovr mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BoxOfFibres.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BoxOfFibres.lean#L34-L44

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_ce.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BoxOfFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {s t : ℕ} (u : Fin t → Fin s)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.ovr_mem (hu : Function.Injective u) (W : Fin s → Finset ℕ) (a : Fin s → ℕ) (n : Fin t → ℕ)
    (ha : a ∈ Fintype.piFinset W) (hn : n ∈ Fintype.piFinset (fun i => W (u i))) :
    ovr u a n ∈ Fintype.piFinset W := by sorry
