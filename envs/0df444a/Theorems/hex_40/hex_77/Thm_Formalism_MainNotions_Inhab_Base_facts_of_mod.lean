-- Prove2me | Theorems.hex_40.hex_77.Thm_Formalism_MainNotions_Inhab_Base_facts_of_mod
-- name    : Formalism.MainNotions.Inhab.Base.facts_of_mod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:21:38.332957+00:00
-- url     : https://prove2.me/theorems/4077b4f8-7280-5c2a-b100-4df023384e49
-- title:
--   Base: facts of mod
-- statement:
--   The Base construction uses the facts of mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L121-L124

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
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
open Formalism.MainNotions.Inhab.Base

theorem Formalism.MainNotions.Inhab.Base.facts_of_mod {g : ℕ} (hp : g.Prime) (hg : g ≡ 1 [MOD B.condN]) :
    ¬ g ∣ B.condN ∧ g ∉ B.small ∧ g ≠ 2 ∧ g ≠ B.q ∧ g ≠ B.d ∧ jacobiSym (-(B.q : ℤ)) g = 1 ∧
      jacobiSym (-(B.d : ℤ)) g = 1 := by sorry
