-- Prove2me | Theorems.hex_2f.hex_a4.Thm_RamanujanLiftTower136_Tower_hecke_well_defined
-- name    : RamanujanLiftTower136.Tower.hecke_well_defined
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:16:22.275152+00:00
-- url     : https://prove2.me/theorems/2fa437cd-4deb-5972-94c7-e99485cfcfb9
-- title:
--   $T_P$ is well defined on ideal classes (independent of the representative)
-- statement:
--   The Hecke operator $T_P$ on functions of ideal classes is well defined: it does not depend on the representative used to compute it.
--
--   **Setting.** For a function $h$ on ideal classes and a class $[I]$, the operator is defined in Section 4 by
--   $$(T_Ph)([I])=\sum_{J\text{ a }P\text{-neighbor of }I}h([J]).$$
--   A $P$-neighbor of $I$ is a locally principal right $E_n$-ideal $J\subseteq I$ with $J_R=I_R$ for $R\ne P$ and $\operatorname{nrd}(J)=P\operatorname{nrd}(I)$. On the platform, `hecke` evaluates this sum at a fixed chosen representative of the class.
--
--   **Statement.** For every $p$, every level $n$, every $h$ and every right ideal $I$, the value of $T_Ph$ at $[I]$ equals the sum over the $P$-neighbors of $I$ itself:
--   $$\texttt{hecke}\;p\;E_n\;h\;[I]=\sum_{J\text{ a }P\text{-neighbor of }I}h([J]).$$
--
--   This is the source's observation that changing the representative from $I$ to $xI$ bijects the neighbors by $J\mapsto xJ$. The completed containments are preserved, $\operatorname{nrd}(xJ)=\operatorname{nrd}(x)\operatorname{nrd}(J)$, and $[xJ]=[J]$.
--
--   **Formalization Note** The sum is a `finsum` over the subtype of neighbors. Its value is $0$ if that set is infinite, and the bijection respects this as well.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 4, definition of T_P before Proposition 4.2: 'Changing the representative from I to xI bijects these neighbors by J ↦ xJ: the completed containments are preserved and nrd(xJ) = nrd(x) nrd(J). Thus T_P is well-defined on ideal classes.'

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem hecke_well_defined :
    ∀ (p n : ℕ) (h : IdealClass → ℂ) (I : Set D),
      hecke p (levelOrder n) h (idealClass I) =
        ∑ᶠ J : {J : Set D // primeNeighbor p (levelOrder n) I J}, h (idealClass J.1) := by sorry
end RamanujanLiftTower136.Tower
