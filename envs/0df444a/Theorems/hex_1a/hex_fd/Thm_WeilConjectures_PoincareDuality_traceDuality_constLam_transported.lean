-- Prove2me | Theorems.hex_1a.hex_fd.Thm_WeilConjectures_PoincareDuality_traceDuality_constLam_transported
-- name    : WeilConjectures.PoincareDuality.traceDuality_constLam_transported
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:45.782445+00:00
-- url     : https://prove2.me/theorems/1afdbfc2-25a8-523c-9655-256b774abbf7
-- title:
--   Duality for the constant sheaf $\Lambda_\nu$ on a finite étale cover of a curve
-- statement:
--   Let $\bar C$ be a smooth proper curve over an algebraically closed field $K$ with $\ell$ invertible, $Z\subset\bar C$ closed with complement $C$, $\mathrm{Tr}$ a trace isomorphism $H^2_c(C,\mathbb Q_\ell/\mathbb Z_\ell)\cong\mathbb Q_\ell/\mathbb Z_\ell$, and $f:\bar C''\to\bar C$ a finite morphism from a smooth proper integral curve whose restriction $f^{-1}(C)\to C$ is finite étale. Then trace duality holds on $C''=\bar C''\setminus f^{-1}(Z)$ for the constant sheaf $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and the trace transported from $\mathrm{Tr}$ along $f$ (`FinPush.trStep1`).
-- source:
--   J. S. Milne, Lectures on Étale Cohomology, Theorem 14.7, steps 2, 3, 5 and 6, pp. 94–96. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_21.hex_d6.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy2
import Definitions.hex_0f.hex_16.Def_WeilConjectures_PoincareDuality_FiniteEtalePushHeavy3
import Mathlib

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

theorem WeilConjectures.PoincareDuality.traceDuality_constLam_transported (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    {X'' : Scheme.{0}} [IsIntegral X''] (c'' : X'' ⟶ Spec (.of K)) [IsProper c'']
    [SmoothOfRelativeDimension 1 c''] (f : X'' ⟶ Cb) [IsFinite f] (hfc : f ≫ c = c'')
    [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]
    (ν : ℕ) :
    TraceDuality ℓ (pullback.fst f i) 1
      (FinPush.trStep1 ℓ i f (ShriekFin.shriekIsoPushforward _) (2 * 1) Tr.toAddMonoidHom)
      (const (openCompl (pullback.fst f i)).toScheme (Lam.{0} ℓ ν)) := by sorry
