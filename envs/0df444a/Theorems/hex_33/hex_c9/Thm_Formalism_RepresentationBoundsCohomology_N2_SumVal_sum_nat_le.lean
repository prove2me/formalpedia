-- Prove2me | Theorems.hex_33.hex_c9.Thm_Formalism_RepresentationBoundsCohomology_N2_SumVal_sum_nat_le
-- name    : Formalism.RepresentationBoundsCohomology.N2.SumVal.sum_nat_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:42:12.864228+00:00
-- url     : https://prove2.me/theorems/33c90741-8f05-5cb2-b755-4c00cfbcad69
-- title:
--   Sum Val: sum nat le
-- statement:
--   The Sum Val construction uses the sum nat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SumVal.lean#L53-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SumVal.lean#L53-L86

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_be.hex_1e.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SumVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.N2.SumVal
open Finset
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem Formalism.RepresentationBoundsCohomology.N2.SumVal.sum_nat_le (n y D : ℕ) (hD : 1 ≤ D) (T : Finset ℕ)
    (hT : ∀ k ∈ T, n < k ∧ k ≤ n + (y + 1) ∧ k ≤ D) :
    ((∑ k ∈ T, padicValNat ℓ k : ℕ) : ℝ) ≤
      ((y : ℝ) + 1) / ((ℓ : ℝ) - 1) + Real.logb ℓ D := by sorry
