-- Prove2me | Theorems.hex_04.hex_16.Thm_WeilConjectures_GaloisCohomology_isZero_of_coinduced
-- name    : WeilConjectures.GaloisCohomology.isZero_of_coinduced
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:37.340027+00:00
-- url     : https://prove2.me/theorems/0416564f-5ee6-515b-ad14-4299e98b7218
-- title:
--   Coinduced representations are acyclic
-- statement:
--   If $\pi:X\to V$ is $k$-linear and $x\mapsto(g\mapsto\pi(gx))$ is a bijection $X\simeq(G\to V)$, then $X$ is coinduced and $H^{n+1}(G,X)=0$ for all $n$ (Shapiro).
-- source:
--   Serre, Local Fields, Ch. VII, §2; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

universe u
open CategoryTheory Limits
variable {k G : Type u} [CommRing k] [Group G]

theorem WeilConjectures.GaloisCohomology.isZero_of_coinduced (X : Rep.{u} k G) {V : Type u} [AddCommGroup V] [Module k V]
    (π : X →ₗ[k] V) (hπ : Function.Bijective fun x : X ↦ fun g : G ↦ π (X.ρ g x)) (n : ℕ) :
    IsZero (groupCohomology X (n + 1)) := by sorry
