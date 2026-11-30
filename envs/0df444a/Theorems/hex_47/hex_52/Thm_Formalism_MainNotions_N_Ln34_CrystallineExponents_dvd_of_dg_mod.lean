-- Prove2me | Theorems.hex_47.hex_52.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_dvd_of_dg_mod
-- name    : Formalism.MainNotions.N.Ln34.CrystallineExponents.dvd_of_dg_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:37.795199+00:00
-- url     : https://prove2.me/theorems/4752337a-ffac-46e6-8661-fb3322bb8669
-- title:
--   Crystalline Exponents: dvd of dg mod
-- statement:
--   The Crystalline Exponents construction uses the dvd of dg mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExistsInfFilVEqBot.lean#L271-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExistsInfFilVEqBot.lean#L271-L325

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]

theorem Formalism.MainNotions.N.Ln34.CrystallineExponents.dvd_of_dg_mod {r : ℕ} {F : ℤ → Submodule LL E} (hFa : Antitone F) (D R : Submodule LL E)
    [FiniteDimensional LL D] (hFD : ∀ a, F a ≤ D) (hDR : D ⊓ R = ⊥) (a₀ a₁ : ℤ) (h₀ : D ≤ F a₀)
    (h₁ : F a₁ = ⊥) {e : Fin r → ℤ → E} (hLB : ∀ m, ∃ M, LB M (e m))
    (he : ∀ m k, e m k ∈ F (-k) ⊔ R)
    (hS : ∀ k : ℤ, ∀ w ∈ F (-k), ∃ c : Fin r → LL,
      (∀ j < k, ∑ m, c m • e m j ∈ F (-j + 1) ⊔ R) ∧ ∑ m, c m • e m k - w ∈ F (-k + 1) ⊔ R)
    (hr : r ≤ finrank LL ↥D) (k : ℕ) (g : Fin r → PowerSeries LL)
    (hg : ∀ j : ℤ, ∑ m, smulS (g m) (e m) j ∈ F ((k : ℤ) - j) ⊔ R) :
    ∀ m, PowerSeries.X ^ k ∣ g m := by sorry
