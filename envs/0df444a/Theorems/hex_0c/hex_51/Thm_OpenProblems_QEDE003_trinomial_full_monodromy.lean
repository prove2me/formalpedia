-- Prove2me | Theorems.hex_0c.hex_51.Thm_OpenProblems_QEDE003_trinomial_full_monodromy
-- name    : OpenProblems.QEDE003.trinomial_full_monodromy
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-29T00:38:39.855814+00:00
-- url     : https://prove2.me/theorems/0c51e37a-bf45-50b9-beab-e3d01be13c27
-- title:
--   QED-E003: full symmetric monodromy of the trinomial cover
-- statement:
--   Let $F$ be a Keller map with a trinomial quotient model of degree $n\ge3$, in the sense of `HasTrinomialModelWith`: the base field $L$ is a purely transcendental extension of $\mathbb{C}(P,Q)$ by one element, and a primitive element $\alpha$ of the source field over $L$ has minimal polynomial
--
--   $$X^n - PX + Q.$$
--
--   Then the geometric monodromy group of the quotient cover is the full symmetric group $S_n$; equivalently,
--
--   $$\operatorname{Nat.card}\bigl(\operatorname{minpoly}_L(\alpha).\mathrm{Gal}\bigr)=n!.$$
--
--   The proof restricts to the line $P=1$ in the trinomial family. The polynomial $X^n-X+Q$ has $n-1$ simple critical points, whose critical values are distinct, so the cover of the $Q$-line has $n-1$ finite branch points with transpositions as local monodromies and is totally ramified at infinity, giving an $n$-cycle. The product of the transpositions is the inverse $n$-cycle. If the monodromy group preserved a nontrivial block system, every transposition would fix each block setwise, so their product could not be an $n$-cycle. Hence the group is primitive; a primitive subgroup of $S_n$ containing a transposition is $S_n$. This child isolates the monodromy argument from the explicit construction.
-- source:
--   Standard monodromy argument for the trinomial family; cf. J. A. Selmer, The irreducibility of certain trinomials, Math. Scand. 4 (1956), and Jordan\u0027s theorem on primitive permutation groups. QED-E003, https://floration.github.io/QED/#QED-E003.

import Mathlib
import Definitions.hex_12.hex_61.Def_QED_E003
import Definitions.hex_7c.hex_db.Def_QED_E003_TrinomialModel

namespace OpenProblems.QEDE003
theorem trinomial_full_monodromy (n : ℕ) (hn : 3 ≤ n)
    (F : Fin 3 → Poly3) (α : K3) (h : HasTrinomialModelWith F n α) :
    Nat.card (minpoly (baseField F) α).Gal = n.factorial := by sorry
end OpenProblems.QEDE003
