-- Prove2me | Theorems.hex_0b.hex_7e.Thm_WeilConjectures_Etale_openCounitLevels_sum_epi
-- name    : WeilConjectures.Etale.openCounitLevels_sum_epi
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:11:55.698823+00:00
-- url     : https://prove2.me/theorems/0b7e6fff-a18e-53ef-8d79-115e27b3f355
-- title:
--   The sum of open counits along a finite open cover is an epimorphism
-- statement:
--   Let $\iota_i:W_i\to X$ ($i<m$) be open immersions covering $X$ and $\nu\in\mathbb N$. The map $\bigoplus_i\iota_{i!}\Lambda_{W_i,\nu}\to\Lambda_{X,\nu}$ induced by the counits $\kappa_i$ (`openCounitLevels`) is an epimorphism of étale sheaves.
--   $\Lambda_{X,\nu}$ denotes the constant étale sheaf $\mathbb Z/\ell^{\nu+1}$ on $X$ (`(CurveTr.Dsh ℓ X).obj ν`), the levels of the system $\nu\mapsto\Lambda_\nu$ with transition maps multiplication by $\ell$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.9, pp. 266–267. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale GrothendieckTopology
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.openCounitLevels_sum_epi (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}} {m : ℕ} (W : Fin m → Scheme.{0})
    (ι : ∀ i, W i ⟶ X) [∀ i, IsOpenImmersion (ι i)] (hcov : ∀ x : X, ∃ i, x ∈ Set.range (ι i)) (ν : ℕ) :
    Epi (biproduct.desc (fun i => (openCounitLevels ℓ (ι i)).app ν)) := by sorry
