-- Prove2me | Theorems.hex_34.hex_bc.Thm_BrownOzawa_IsNuclearMap_comp_left
-- name    : BrownOzawa.IsNuclearMap.comp_left
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:56:04.651765+00:00
-- url     : https://prove2.me/theorems/34bc494b-2965-5120-ab68-da6a18f3c986
-- title:
--   A nuclear map followed by a c.c.p. map is nuclear
-- statement:
--   Let $A,B,C$ be C$^*$-algebras, $\theta\colon A\to B$ a nuclear map and $\gamma\colon B\to C$ a completely positive contraction ($\|\gamma(b)\|\le\|b\|$). Then $\gamma\circ\theta\colon A\to C$ is nuclear.
--
--   Here $\theta$ is nuclear if for every finite $F\subseteq A$ and $\varepsilon>0$ there are completely positive contractions $\varphi\colon A\to M_k(\mathbb C)$, $\psi\colon M_k(\mathbb C)\to B$ with $\|\psi(\varphi(a))-\theta(a)\|<\varepsilon$ for $a\in F$.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Chapter 2, nuclear maps and the completely positive approximation property. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_1b.hex_c7.Def_BrownOzawa_Nuclear
import Mathlib

open scoped ComplexOrder CStarAlgebra

noncomputable section

section
open BrownOzawa

section

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

theorem BrownOzawa.IsNuclearMap.comp_left {θ : A → B} (hθ : IsNuclearMap θ) (γ : B →CP C)
    (hγ : ∀ b, ‖γ b‖ ≤ ‖b‖) : IsNuclearMap (γ ∘ θ) := by sorry
