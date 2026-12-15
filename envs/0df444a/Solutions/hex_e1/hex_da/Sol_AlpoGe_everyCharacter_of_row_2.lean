-- Prove2me | solution 2 for AlpoGe.everyCharacter_of_row
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:06:34.435853+00:00
-- url     : https://prove2.me/submissions/8dbd017d-539c-4206-8241-eb004f1be870

import Mathlib
import Definitions.hex_78.hex_7c.Def_AlpoGeB008
import Theorems.hex_12.hex_ce.Thm_GRH_dirichlet_zero_free_bound

/- ASSEMBLY CANDIDATE ONLY: the exact logical interface was checked locally;
the live imported platform dependency module was not recompiled here. -/

set_option autoImplicit false

/-- Interface check for the unconditional all-character input. -/
theorem allCharacterZeroFree {ρ : Prop} (_H : ρ)
    (Z : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
      (1 / 2 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) →
        DirichletCharacter.LFunction χ s ≠ 0) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
        DirichletCharacter.LFunction χ s ≠ 0 := by
  intro N _ χ s hs hpole
  exact Z χ hs (by tauto)

#print axioms allCharacterZeroFree


/-- Exact target type for `e1da288d-e43c-4aad-9426-dbbba4ff8418`. -/
theorem solution
    (H : UpperTheory.GalStar.Row0b fun h rc => UpperTheory.Zero.LLC.IsRecT h rc) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
        DirichletCharacter.LFunction χ s ≠ 0 := by
  exact allCharacterZeroFree H GRH.dirichlet_zero_free_bound
