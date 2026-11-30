-- Prove2me | Theorems.hex_37.hex_61.Thm_UpperTheory_V_AlgebraTools_ultra_fin
-- name    : UpperTheory.V.AlgebraTools.ultra_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:23.028231+00:00
-- url     : https://prove2.me/theorems/37612cf5-8afe-5639-8abc-814a49f1037c
-- title:
--   Algebra Tools: ultra fin
-- statement:
--   The Algebra Tools construction uses the ultra fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/UltraFin.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/UltraFin.lean#L7-L20

import Mathlib
import Definitions.hex_e8.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ProfDefs
import Definitions.hex_7b.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct

theorem UpperTheory.V.AlgebraTools.ultra_fin :
    ∀ (ι Z : Type) (U : Ultrafilter ι) (a : ι → Z) (s : Set Z), s.Finite → (∀ᶠ i in (U : Filter ι), a i ∈ s) →
      ∃! z, z ∈ s ∧ ∀ᶠ i in (U : Filter ι), a i = z := by sorry
