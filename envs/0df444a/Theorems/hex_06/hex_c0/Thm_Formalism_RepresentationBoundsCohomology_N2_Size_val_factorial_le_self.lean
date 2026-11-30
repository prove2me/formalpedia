-- Prove2me | Theorems.hex_06.hex_c0.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_val_factorial_le_self
-- name    : Formalism.RepresentationBoundsCohomology.N2.Size.val_factorial_le_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:04:08.811808+00:00
-- url     : https://prove2.me/theorems/06c0ceae-b116-4611-a0ef-e43a6a60194c
-- title:
--   Size: val factorial le self
-- statement:
--   The Size construction uses the val factorial le self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SizeBoundSecondCase.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SizeBoundSecondCase.lean#L100-L102

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_c8.hex_7d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SizeBoundSecondCase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.N2.Size
open Finset
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem Formalism.RepresentationBoundsCohomology.N2.Size.val_factorial_le_self (n : ℕ) : padicValNat ℓ n.factorial ≤ n := by sorry
