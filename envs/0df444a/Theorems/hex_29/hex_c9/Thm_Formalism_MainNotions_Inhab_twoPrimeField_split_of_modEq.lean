-- Prove2me | Theorems.hex_29.hex_c9.Thm_Formalism_MainNotions_Inhab_twoPrimeField_split_of_modEq
-- name    : Formalism.MainNotions.Inhab.twoPrimeField_split_of_modEq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:21:34.013351+00:00
-- url     : https://prove2.me/theorems/29c90194-436b-5db4-8ac6-7b706956f69c
-- title:
--   Inhab: two Prime Field split of mod Eq
-- statement:
--   The Inhab construction uses the two Prime Field split of mod Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L138-L147

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)

theorem Formalism.MainNotions.Inhab.twoPrimeField_split_of_modEq (u0 : R.A) (ex : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hm : p ≡ 1 [MOD B.condN]) :
    (host2 B u0 ex).cls p = .splitK ∧
      (placesOver (host2 B u0 ex).E p).ncard = Module.finrank ℚ (host2 B u0 ex).E ∧
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (host2 B u0 ex).E)).ncard =
        Module.finrank ℚ (host2 B u0 ex).E := by sorry
