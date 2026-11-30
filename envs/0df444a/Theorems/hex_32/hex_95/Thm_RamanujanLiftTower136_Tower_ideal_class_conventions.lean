-- Prove2me | Theorems.hex_32.hex_95.Thm_RamanujanLiftTower136_Tower_ideal_class_conventions
-- name    : RamanujanLiftTower136.Tower.ideal_class_conventions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:41:10.978808+00:00
-- url     : https://prove2.me/theorems/3295311b-899c-5927-84c5-8e1ec1bbfe96
-- title:
--   §3.6: ideal equivalence, left orders $A_L(xI)=xA_L(I)x^{-1}$, and $\mathrm{nrd}(xI)=\mathrm{nrd}(x)\mathrm{nrd}(I)$
-- statement:
--   This formalizes the basic conventions about quaternion ideals in Section 3.6 of the paper. They make the class sets $\mathrm{Cl}(A)$, left orders, and ideal norms well behaved under change of representative.
--
--   **Setting.** For a set $I\subseteq D$, its *left order* is $A_L(I)=\{x\in D: xI\subseteq I\}$. Two sets are *equivalent*, $I\sim J$, if $J=xI$ for some $x\in D^\times$. The *reduced norm* of $I$ is the $\mathcal O_F$-submodule
--   $$\mathrm{nrd}(I)=\big(\mathrm{nrd}(x):x\in I\big)\subseteq F .$$
--
--   **Statement.**
--
--   1. $\sim$ is an equivalence relation, so $\mathrm{Cl}(A)$ is a set of equivalence classes.
--
--   2. $A_L(I)$ contains $1$ and is closed under multiplication. When $I$ is an $\mathcal O_F$-lattice it is also closed under addition.
--
--   3. Equivalent ideals have conjugate left orders:
--   $$A_L(xI)=x\,A_L(I)\,x^{-1}\qquad(x\in D^\times).$$
--   So the left orders and their unit groups (projective unit stabilizers) depend only on the class.
--
--   4. Reduced norms scale by the norm of the multiplier:
--   $$\mathrm{nrd}(xI)=\mathrm{nrd}(x)\,\mathrm{nrd}(I)\qquad(x\in D).$$
--   This is the identity "$\mathrm{nrd}(xJ)=\mathrm{nrd}(x)\,\mathrm{nrd}(J)$" used in Section 4 to show that $J\mapsto xJ$ bijects the $P$-neighbors of $I$ and $xI$.
--
--   **Formalization Note** $\mathrm{nrd}(x)\,\mathrm{nrd}(I)$ is the image of the submodule $\mathrm{nrd}(I)$ under multiplication by $\mathrm{nrd}(x)$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.6: 'Two locally principal right ideals I, J are equivalent if J = xI for one x ∈ D^×. Their finite set of equivalence classes is Cl(A) ... The left order of I is A_L(I) = {x ∈ D : xI ⊆ I} ... the reduced norm of an ideal is the fractional ideal nrd(I) = (nrd(x) : x ∈ I)'; and Section 4: 'Changing the representative from I to xI bijects these neighbors by J ↦ xJ: the completed containments are preserved and nrd(xJ) = nrd(x) nrd(J).'

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem ideal_class_conventions :
    (∀ I : Set D, idealEquivalent I I) ∧
    (∀ I J : Set D, idealEquivalent I J → idealEquivalent J I) ∧
    (∀ I J K : Set D, idealEquivalent I J → idealEquivalent J K → idealEquivalent I K) ∧
    (∀ I : Set D, (1 : D) ∈ leftOrder I ∧ ∀ x ∈ leftOrder I, ∀ y ∈ leftOrder I, x * y ∈ leftOrder I) ∧
    (∀ I : Set D, fullLattice I → ∀ x ∈ leftOrder I, ∀ y ∈ leftOrder I, x + y ∈ leftOrder I) ∧
    (∀ (I : Set D) (x : Dˣ), leftOrder ((fun a => (x : D) * a) '' I) =
      (fun a => (x : D) * a * ((x⁻¹ : Dˣ) : D)) '' leftOrder I) ∧
    (∀ (I : Set D) (x : D),
      idealNorm ((fun a => x * a) '' I) = (idealNorm I).map (LinearMap.mulLeft OF (nrd x))) := by sorry
end RamanujanLiftTower136.Tower
