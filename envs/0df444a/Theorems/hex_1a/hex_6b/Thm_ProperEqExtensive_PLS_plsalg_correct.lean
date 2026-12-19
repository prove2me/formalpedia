-- Prove2me | Theorems.hex_1a.hex_6b.Thm_ProperEqExtensive_PLS_plsalg_correct
-- name    : ProperEqExtensive.PLS.plsalg_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:31:38.294169+00:00
-- url     : https://prove2.me/theorems/1a6be6a1-3734-5c42-b036-d23f98b88b3a
-- title:
--   Local optima of the plan-mixture search are exact proper equilibria
-- statement:
--   Correctness of the plan-mixture local search of Theorem 5.7(3): every local optimum decodes to an exact normal-form proper equilibrium.
--
--   Let $\Gamma$ be a potential extensive-form game, let $c=\Gamma.\mathrm{enc}\,\Vert\, r$ (the game code followed by any suffix), and let $N=N(c)$ be the number of vertex bits. Let $S,V$ be the successor and value maps of the local search (definition `ProperEqExtensive_PLSAlg`) and $A$ the answer decoder. Then:
--
--   1. for every $w\in\{0,1\}^N$ the strings $S(c,w)$ and $V(c,w)$ have exactly $N$ bits;
--   2. for every $v\in\{0,1\}^N$ with
--
--   $$
--   \mathrm{val}\big(V(c,v)\big)\le \mathrm{val}\big(V(c,S(c,v))\big)
--   $$
--
--   (a LocalOpt solution, $\mathrm{val}$ the binary value), there is a rational profile $x$ such that $A(c,\mathrm{enc}(v))$ is the code of $x$ and $x$ is a normal-form proper equilibrium point of $\Gamma$.
--
--   The proof follows the paper. At a local optimum the vertex is valid and no player gains by switching to its good vertex. This holds because $V$ is a constant minus the integer hybrid potential, which strictly increases along improving moves. The good vertex is a best plan mixture by the Lemma 4.1 ranking and a rearrangement argument. Hence the profile of plan mixtures at $\eta^*=1/B$ has no profitable plan-mixture deviation, and the threshold theorem for plan mixtures shows that the profile of top-ranked pure plans is a normal-form proper equilibrium.
--
--   **Formalization Note** $\mathrm{enc}(v)$ is `ProperEqExtensive.encBits`, $\mathrm{val}$ is `bitsVal`, inputs are framed by `AMRangeAvoid.Characterization.tupleCode`, and the equilibrium is `Γ.IsNFProperEqPoint (Γ.ofRat x)`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3), PDF pp. 17-18; Lemma 4.1 (p. 11); plan-mixture threshold (Sec. 5)

import Mathlib
import Definitions.hex_08.hex_e2.Def_ProperEqExtensive_PLSAlg
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.PLS

open ProperEqExtensive ProperEqExtensive.PLSA AMRangeAvoid.Characterization

theorem plsalg_correct (Γ : EFG) (hΓ : Γ.IsPotential) (r : List Bool) :
    (∀ w : List Bool, w.length = NF (Γ.enc ++ r) →
      (SF (tupleCode [Γ.enc ++ r, w])).length = NF (Γ.enc ++ r) ∧
      (VF (tupleCode [Γ.enc ++ r, w])).length = NF (Γ.enc ++ r)) ∧
    ∀ v : List Bool, v.length = NF (Γ.enc ++ r) →
      bitsVal (VF (tupleCode [Γ.enc ++ r, v])) ≤
        bitsVal (VF (tupleCode [Γ.enc ++ r, SF (tupleCode [Γ.enc ++ r, v])])) →
      ∃ xq : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ,
        ansF (Γ.enc ++ r) (encBits v) = Γ.encProfile xq ∧ Γ.IsNFProperEqPoint (Γ.ofRat xq) := by sorry

end ProperEqExtensive.PLS
