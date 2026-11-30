-- Prove2me | Theorems.hex_28.hex_d2.Thm_UpperTheory_V_Chr_nuSum
-- name    : UpperTheory.V.Chr.nuSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:40:01.80733+00:00
-- url     : https://prove2.me/theorems/28d2f78e-2e03-5f0c-994a-a5ee42fc343a
-- title:
--   Chr: nu Sum
-- statement:
--   The Chr construction uses the nu Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/FactLeLog.lean#L53-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/FactLeLog.lean#L53-L90

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_FactLeLog
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr

theorem UpperTheory.V.Chr.nuSum :
    (∀ l N : ℕ, l.Prime → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∑ e ∈ Finset.Ico 1 t, (LDataCardLeFinrank.nuBound l N e : ℝ) ≤ C * (t * Real.log t)) ∧
          ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (f a : ℕ → ℕ∞) (b : ℕ → ℕ) (t : ℕ) (B B' : ℝ), (∀ e, 0 < e → e < t → a e ≠ ⊤ ∧ f e ≤ a e * eO l O + (b e : ℕ∞) * eO l O) →
            ∑ e ∈ Finset.Ico 1 t, ((a e).toNat : ℝ) ≤ B → ∑ e ∈ Finset.Ico 1 t, (b e : ℝ) ≤ B' → SumLe l O f t (B + B') := by sorry
