-- Prove2me | Theorems.hex_18.hex_82.Thm_Formalism_ExponentWindows_linExt_mem_of_mem_ext
-- name    : Formalism.ExponentWindows.linExt_mem_of_mem_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:31:40.447807+00:00
-- url     : https://prove2.me/theorems/1882594b-875b-493a-9cd9-6d524bf99f6b
-- title:
--   Exponent Windows: lin Ext mem of mem ext
-- statement:
--   The Exponent Windows construction uses the lin Ext mem of mem ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L254-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L254-L271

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

theorem Formalism.ExponentWindows.linExt_mem_of_mem_ext (g : (Fin r → O) →ₗ[O] O) (V : Submodule O (Fin r → O)) (a : O)
    (hg : ∀ v ∈ V, g v ∈ Ideal.span {a}) (u : Fin r → PowerSeries O) (hu : u ∈ ext V) :
    linExt g u ∈ Ideal.span {C a} := by sorry
