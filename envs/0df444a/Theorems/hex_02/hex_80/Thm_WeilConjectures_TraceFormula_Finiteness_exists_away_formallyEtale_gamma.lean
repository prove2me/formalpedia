-- Prove2me | Theorems.hex_02.hex_80.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_formallyEtale_gamma
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_away_formallyEtale_gamma
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:26.966582+00:00
-- url     : https://prove2.me/theorems/02805844-ec9b-542c-a251-1b1ef58693c0
-- title:
--   Global sections of a proper smooth scheme are generically étale
-- statement:
--   For a noetherian domain $R$ and $h:X\to\operatorname{Spec}R$ proper and smooth, there is $b\ne0$ in $R$ such that the localization of $\Gamma(X,\mathcal O_X)$ at the image of $b$ is formally étale over $R$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.TraceFormula.Finiteness.exists_away_formallyEtale_gamma {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {X : Scheme.{0}} (h : X ⟶ Spec (.of R)) [IsProper h] [Smooth h] :
    letI := ((Scheme.ΓSpecIso (.of R)).inv ≫ h.appTop).hom.toAlgebra
    ∃ b : R, b ≠ 0 ∧ Algebra.FormallyEtale R (Localization.Away (algebraMap R Γ(X, ⊤) b)) := by sorry
