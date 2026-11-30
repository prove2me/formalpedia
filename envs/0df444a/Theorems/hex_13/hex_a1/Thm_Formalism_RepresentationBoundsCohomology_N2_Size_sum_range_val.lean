-- Prove2me | Theorems.hex_13.hex_a1.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_sum_range_val
-- name    : Formalism.RepresentationBoundsCohomology.N2.Size.sum_range_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:04:02.410578+00:00
-- url     : https://prove2.me/theorems/13a12b3b-bdd0-4f2d-bedd-3d5ec8944cf2
-- title:
--   Size: sum range val
-- statement:
--   The Size construction uses the sum range val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SizeBoundSecondCase.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SizeBoundSecondCase.lean#L28-L35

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

theorem Formalism.RepresentationBoundsCohomology.N2.Size.sum_range_val (n : ℕ) :
    (∑ k ∈ range (n + 1), padicValNat ℓ k) = padicValNat ℓ n.factorial := by sorry
