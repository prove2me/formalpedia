-- Prove2me | Theorems.hex_02.hex_9c.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_H_of_galois
-- name    : WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_galois
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:10:17.900345+00:00
-- url     : https://prove2.me/theorems/029ce7fa-660a-5d9e-aef9-8d41d875c4da
-- title:
--   Cohomological dimension of a field via a Galois trivialization
-- statement:
--   Let $M/F$ be finite Galois and $\ell$ prime, and assume $H^{m+2}(\operatorname{Spec}E,\mathbb Z/\ell)=0$ for every intermediate field $F\subset E\subset M$ and every $m$. If $N$ is a sheaf on $\operatorname{Spec}F$ killed by $\ell$ whose restriction to $\operatorname{Spec}M$ is isomorphic to the constant sheaf with finite value $A$, then $H^{m+2}(\operatorname{Spec}F,N)=0$ for every $m$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_73.hex_04.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroup

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale CategoryTheory.Abelian
open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech WeilConjectures.Etale.LocConstU
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (F M : Type) [Field F] [Field M] [Algebra F M] [FiniteDimensional F M] [IsGalois F M]

theorem WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_galois (ℓ : ℕ) [Fact ℓ.Prime]
    (hK : ∀ (E : IntermediateField F M) (m : ℕ),
      Subsingleton ((constZN (SpecK E) ℓ).H (m + 2)))
    (N : SmallEtaleAbelianSheaf (SpecK F)) (A : Ab.{1}) [Finite (ToType A)]
    (e : (restr (jM F M)).obj N ≅ LC A) (hℓN : ℓ • 𝟙 N = 0) (m : ℕ) :
    Subsingleton (N.H (m + 2)) := by sorry
