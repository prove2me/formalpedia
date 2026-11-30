-- Prove2me | Theorems.hex_1f.hex_69.Thm_OAI_StableCoordinate_principal_package
-- name    : OAI.StableCoordinate.principal_package
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T16:52:36.01921+00:00
-- url     : https://prove2.me/theorems/1f69fd30-de02-52da-aae5-8ae9be857dea
-- title:
--   Theorem 1.1 and Corollary 1.2 — a degree-five stable coordinate in four variables that is not a coordinate
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1.** In $R = \mathbf{C}[x_1, x_2, x_3, x_4]$, put $Q = x_2^2 - x_4^2 + x_1x_3$, $f = x_1 - 2Q\bigl(Q(x_2 + x_4) + x_1x_4\bigr)$. (1.1) There is a $\mathbf{C}$-algebra automorphism of $R[w]$ sending $f$ to $x_1$, but there is no such automorphism of $R$.” And p. 1: “**Corollary 1.2.** For every $\lambda \in \mathbf{C}$, the hypersurface $f^{-1}(\lambda) \subset \mathbb{A}^4$ is isomorphic to $\mathbb{A}^3$ and its embedding in $\mathbb{A}^4$ is not rectifiable.”
--
--   The statement is `PrincipalPackage` of the bundle `Def_StableCoordinateFour`, with $f$ the polynomial above, written in variables numbered from $0$ (the paper's $x_1, \dots, x_4$ are $X_0, \dots, X_3$). It is the conjunction of:
--
--   1. the total degree of $f$ is $5$ (the paper's abstract calls $f$ a degree-five polynomial);
--   2. there is a $\mathbb{C}$-algebra automorphism of $\mathbb{C}[X_0, \dots, X_4]$ sending $f$, regarded as a polynomial in five variables not involving $X_4$, to $X_0$;
--   3. there is no $\mathbb{C}$-algebra automorphism of $\mathbb{C}[X_0, \dots, X_3]$ sending $f$ to $X_0$;
--   4. for every $t \in \mathbb{C}$, the quotient $\mathbb{C}[X_0, \dots, X_3]/(f - t)$ is isomorphic as a $\mathbb{C}$-algebra to $\mathbb{C}[X_0, X_1, X_2]$;
--   5. for every $t \in \mathbb{C}$, no $\mathbb{C}$-algebra automorphism of $\mathbb{C}[X_0, \dots, X_3]$ maps the ideal $(f - t)$ onto the ideal $(X_0)$.
--
--   *Formalization note.* The statement is OpenAI's comparator theorem, unchanged. It joins the paper's Theorem 1.1 (items 2 and 3), the degree stated in the abstract (item 1) and Corollary 1.2 (items 4 and 5). The paper's “the hypersurface $f^{-1}(\lambda) \subset \mathbb{A}^4$ is isomorphic to $\mathbb{A}^3$” is stated through the quotient ring $\mathbb{C}[X_0, \dots, X_3]/(f - t)$, and non-rectifiability through ideals. The embedding of the fiber in $\mathbb{A}^4$ is not named: it appears only through its ideal $(f - t)$, whose quotient item 4 identifies with a polynomial ring in three variables. Where the paper's definition of rectifiable asks for some coordinate hyperplane, item 5 names the single hyperplane $X_0 = 0$; an automorphism taking $(f - t)$ to $(X_i)$, followed by the exchange of the variables $X_i$ and $X_0$, takes it to $(X_0)$. The paper argues in the same terms in the proof of Corollary 1.2, p. 2: “If an ambient automorphism takes $f^{-1}(\lambda)$ to a coordinate hyperplane, it takes its defining principal ideal to the ideal of a coordinate.”
-- source:
--   OpenAI, A stable coordinate that is not a coordinate in four variables, OpenAI Math Release preprint, October 5, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-stable-coordinate-that-is-not-a-coordinate-in-four-variables-October-5-2026/stable-coordinate-four-variables.pdf, p. 1, Theorem 1.1 and Corollary 1.2; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StableCoordinateFour.lean (result family 049), Apache License 2.0

import Definitions.hex_1e.hex_12.Def_StableCoordinateFour

namespace OAI.StableCoordinate

theorem principal_package : PrincipalPackage := by
  sorry

end OAI.StableCoordinate
