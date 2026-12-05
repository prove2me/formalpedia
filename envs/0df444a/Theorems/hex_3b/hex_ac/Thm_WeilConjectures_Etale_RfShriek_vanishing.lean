-- Prove2me | Theorems.hex_3b.hex_ac.Thm_WeilConjectures_Etale_RfShriek_vanishing
-- name    : WeilConjectures.Etale.RfShriek.vanishing
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:04.573833+00:00
-- url     : https://prove2.me/theorems/3bace8d8-9097-5819-a70a-4a3e30a5e2b7
-- title:
--   Vanishing of $R^q\bar f_*j_!$ above twice the fibre dimension
-- statement:
--   Let $j:U\to P$ be an open immersion and $\bar f:P\to S$ proper, $S$ locally noetherian, $\bar f$ locally projective over a perfect field $K$, $d$ a bound for the dimensions of the fibres of $\bar f\circ j$, and $\ell$ invertible on $S$ (universe $0$). For every abelian sheaf $F$ on $U_{ét}$ killed by a power of $\ell$ and every $q>2d$, $R^q\bar f_*(j_!F)=0$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 92.2 (tag 095U): $R^qf_*F=0$ for $q>2n$ when $f$ is proper with fibres of dimension $\le n$ and $F$ torsion, p. 187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.RfShriek
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
universe u
open WeilConjectures.Etale
variable {U P S : Scheme.{u}} (j : U ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)

theorem WeilConjectures.Etale.RfShriek.vanishing {U P S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper fbar] (K : Type) [Field K] [PerfectField K]
    (hproj : TraceFormula.Additivity.LocallyProjective K fbar) (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ fbar).base ⁻¹' {s}) ≤ d)
    (ℓ : ℕ) (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (F : SmallEtaleAbelianSheaf U)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (q : ℕ) (hq : 2 * d < q) :
    IsZero ((higher j fbar q).obj F) := by sorry
