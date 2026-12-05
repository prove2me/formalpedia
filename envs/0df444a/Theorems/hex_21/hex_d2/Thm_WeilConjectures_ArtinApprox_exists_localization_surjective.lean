-- Prove2me | Theorems.hex_21.hex_d2.Thm_WeilConjectures_ArtinApprox_exists_localization_surjective
-- name    : WeilConjectures.ArtinApprox.exists_localization_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:39:58.989172+00:00
-- url     : https://prove2.me/theorems/21d23964-4416-488a-800c-7dfb9fdf3b62
-- title:
--   A local essentially finite type algebra with finite residue field is a quotient of a localized polynomial ring
-- statement:
--   Let $K$ be a field and $B$ a local $K$-algebra essentially of finite type whose residue field is finite over $K$. There are $n$ and a maximal ideal $\mathfrak m\subseteq K[X_1,\dots,X_n]$ with $K[X]/\mathfrak m$ finite over $K$ (separable over $K$ if the residue field of $B$ is), and a surjective ring map $K[X]_{\mathfrak m}\to B$.
-- source:
--   Auxiliary lemma of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option backward.isDefEq.respectTransparency false
open IsLocalRing MvPolynomial
universe u
variable {K : Type u} [Field K]

theorem WeilConjectures.ArtinApprox.exists_localization_surjective (B : Type u) [CommRing B] [IsLocalRing B] [Algebra K B]
    [Algebra.EssFiniteType K B] (hB : Module.Finite K (ResidueField B)) :
    ∃ (n : ℕ) (𝔪 : Ideal (MvPolynomial (Fin n) K)) (_ : 𝔪.IsMaximal),
      Module.Finite K (MvPolynomial (Fin n) K ⧸ 𝔪) ∧
      (Algebra.IsSeparable K (ResidueField B) →
        Algebra.IsSeparable K (MvPolynomial (Fin n) K ⧸ 𝔪)) ∧
      ∃ π : Localization.AtPrime 𝔪 →+* B, Function.Surjective π := by sorry
