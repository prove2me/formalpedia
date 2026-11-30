-- Prove2me | Theorems.hex_21.hex_fd.Thm_Formalism_ZeroFreeDirichlet_norm_character_sum_Icc_le
-- name    : Formalism.ZeroFreeDirichlet.norm_character_sum_Icc_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:41:07.358922+00:00
-- url     : https://prove2.me/theorems/21fd2367-b02a-4c70-b916-cee5b8415a1d
-- title:
--   Zero Free Dirichlet: norm character sum Icc le
-- statement:
--   The Zero Free Dirichlet construction uses the norm character sum Icc le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/ExceptionalZeroBounds/LGrowth.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/ExceptionalZeroBounds/LGrowth.lean#L39-L51

import Definitions.hex_5e.hex_69.Def_Formalism_LandauZeroFreeBounds_NoZeroComplexOf
import Definitions.hex_4d.hex_39.Def_Formalism_LFunctionBounds_LFunctionBoundsProofs_LPartialSum
import Definitions.hex_8d.hex_80.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Finset
noncomputable section
open Formalism Formalism.ZeroFreeDirichlet

theorem Formalism.ZeroFreeDirichlet.norm_character_sum_Icc_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ n ∈ Icc 1 M, χ (n : ZMod q)‖ ≤ (q : ℝ) + 1 := by sorry
