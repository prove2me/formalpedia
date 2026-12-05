-- Prove2me | Theorems.hex_09.hex_a1.Thm_WeilConjectures_PoincareDuality_traceDuality_pushforward_const
-- name    : WeilConjectures.PoincareDuality.traceDuality_pushforward_const
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T22:45:24.321474+00:00
-- url     : https://prove2.me/theorems/09a1b3c2-e892-52d8-9d47-df7ac5117d58
-- title:
--   Trace duality for pushforwards of constant sheaves
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. For a connected finite étale surjective $\pi:U'\to U$ and $G$ isomorphic to a finite constant sheaf killed by a power of $\ell$, trace duality holds for $\pi_*G$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]
include c

theorem WeilConjectures.PoincareDuality.traceDuality_pushforward_const (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    {U' : Scheme.{0}} (π : U' ⟶ (openCompl i).toScheme) [IsFinite π] [AlgebraicGeometry.Etale π]
    [Surjective π] [ConnectedSpace U'] (G : SmallEtaleAbelianSheaf U') (A : Ab.{1})
    [Finite (ToType A)] (e : G ≅ const U' A) {N : ℕ} (hA : (ℓ ^ N) • 𝟙 A = 0) :
    TraceDuality ℓ i 1 Tr.toAddMonoidHom ((smallEtalePushforward π).obj G) := by sorry
