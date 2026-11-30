-- Prove2me | Theorems.hex_39.hex_85.Thm_Nikodym_Scaffold_pt_injOn
-- name    : Nikodym.Scaffold.pt_injOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:30.406749+00:00
-- url     : https://prove2.me/theorems/39858eae-b448-4c13-bbf8-3250f23e3558
-- title:
--   Scaffold: pt inj On
-- statement:
--   Blueprint T01a: the point map `(a, w) ↦ p(a, w)` is injective on `A ^ k × B`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L292-L308
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L292-L308

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}

theorem Nikodym.Scaffold.pt_injOn (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    (hγ : γ = 1 / 10) {A : Finset R} (hA : A ⊆ S.boxFinset (γ * Params.M n q))
    {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ) :
    Set.InjOn (fun p : (Fin k → R) × (Fin k → R) ↦ pt φ n q k p.1 p.2)
      ((Fintype.piFinset fun _ : Fin k ↦ A : Finset (Fin k → R)) ×ˢ (B : Set (Fin k → R))) := by sorry
