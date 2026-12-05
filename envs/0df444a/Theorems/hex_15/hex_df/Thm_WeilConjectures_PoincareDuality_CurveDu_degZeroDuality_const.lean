-- Prove2me | Theorems.hex_15.hex_df.Thm_WeilConjectures_PoincareDuality_CurveDu_degZeroDuality_const
-- name    : WeilConjectures.PoincareDuality.CurveDu.degZeroDuality_const
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:58.468984+00:00
-- url     : https://prove2.me/theorems/15dfa68c-a237-55ef-bd92-daf0bf8b11cc
-- title:
--   Degree-zero duality for the constant sheaf $\mathbb Z/\ell^{\nu+1}$ on a connected curve
-- statement:
--   Let $\bar C$ be a curve over an algebraically closed field $K$ of characteristic prime to $\ell$, $Z\subset\bar C$ closed with nonempty connected complement $C$, and $\mathrm{Tr}:H^2_c(C,\mathbb Q_\ell/\mathbb Z_\ell)\cong\mathbb Q_\ell/\mathbb Z_\ell$ any isomorphism. Then degree-zero duality holds for the constant sheaf $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ on $C$: the pairing with $\mathrm{Tr}$ identifies $H^0(C,\mathbb Q_\ell/\mathbb Z_\ell[\ell^{\nu+1}])$ with $\operatorname{Hom}(H^2_c(C,\Lambda_\nu),\mathbb Q_\ell/\mathbb Z_\ell)$ (`DegZeroDuality`).
-- source:
--   J. S. Milne, Lectures on Étale Cohomology, Theorem 14.7, step 3, p. 95; E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, 1.7 and 1.15. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f1.hex_1c.Def_WeilConjectures_PoincareDuality_RelDualityTrace

open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.ExtQ WeilConjectures.PoincareDuality.CurveTr
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]
include c

theorem WeilConjectures.PoincareDuality.CurveDu.degZeroDuality_const (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    [PreconnectedSpace (openCompl i).toScheme] [Nonempty (openCompl i).toScheme] (ν : ℕ) :
    DegZeroDuality ℓ i 1 Tr.toAddMonoidHom (const (openCompl i).toScheme (Lam.{0} ℓ ν)) := by sorry
