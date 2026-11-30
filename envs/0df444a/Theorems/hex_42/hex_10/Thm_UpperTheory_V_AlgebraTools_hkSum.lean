-- Prove2me | Theorems.hex_42.hex_10.Thm_UpperTheory_V_AlgebraTools_hkSum
-- name    : UpperTheory.V.AlgebraTools.hkSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:28.518438+00:00
-- url     : https://prove2.me/theorems/42103350-55c0-4b5e-9797-3d37d9b13a89
-- title:
--   Algebra Tools: hk Sum
-- statement:
--   The Algebra Tools construction uses the hk Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkSum.lean#L9-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkSum.lean#L9-L76

import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
import Definitions.hex_d9.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkSandwich
import Definitions.hex_ab.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkFaith
import Definitions.hex_9f.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkSpan
import Definitions.hex_ee.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDualExp
import Definitions.hex_84.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Equiv UpperTheory.V.AlgebraTools.Hk

theorem UpperTheory.V.AlgebraTools.hkSum :
    ∀ (R : Type) [CommRing R] [IsDomain R] (n : ℕ) (q : R) (H : Type) [Ring H] [Algebra R H] (b : Bern n q H), b.Faithful → ∀ (ι : Type) [Fintype ι] (a c : ι → MvPolynomial (Fin n) R), IsDual a c →
      ∑ i, b.th (a i) * b.one * b.th (c i) = b.th (NN n q) := by sorry
