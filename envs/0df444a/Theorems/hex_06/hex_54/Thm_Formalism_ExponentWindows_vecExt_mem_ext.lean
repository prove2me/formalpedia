-- Prove2me | Theorems.hex_06.hex_54.Thm_Formalism_ExponentWindows_vecExt_mem_ext
-- name    : Formalism.ExponentWindows.vecExt_mem_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:32:25.58796+00:00
-- url     : https://prove2.me/theorems/0654e946-d595-4a64-80af-2811db42e0aa
-- title:
--   Exponent Windows: vec Ext mem ext
-- statement:
--   The Exponent Windows construction uses the vec Ext mem ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L282-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L282-L286

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}

theorem Formalism.ExponentWindows.vecExt_mem_ext (f : (Fin r → O) →ₗ[O] (Fin r → O)) (W : Submodule O (Fin r → O))
    (hf : ∀ v, f v ∈ W) (u : Fin r → PowerSeries O) : vecExt f u ∈ ext W := by sorry
