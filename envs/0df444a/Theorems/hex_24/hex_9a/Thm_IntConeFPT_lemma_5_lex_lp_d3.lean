-- Prove2me | Theorems.hex_24.hex_9a.Thm_IntConeFPT_lemma_5_lex_lp_d3
-- name    : IntConeFPT.lemma_5_lex_lp_d3
-- status  : Proved
-- author  : @ohnesorgefelix
-- created : 2026-11-30T10:19:54.432128+00:00
-- url     : https://prove2.me/theorems/249a710e-45fa-5189-b305-527bf84a499f
-- title:
--   Lemma 5, LP stage — $\Phi_r$, an optimal dual pair and a lexicographically optimal basic representation on $\le d+k+1$ fiber vertices ($d^3$ bound)
-- statement:
--   Variant of `IntConeFPT.lemma_5_lex_lp` with the oracle time bound $2^{C d^3}\cdot L^C$ (`oracleBound3`) in place of $2^{C d^2\log_2(d+1)}\cdot L^C$; it rests on the $d^3$ version of Lemma 29 (`IntConeFPT.lemma_29_d3`).
--
--   Fix a valid instance, a type $t$, a residue $r\in\{0,\dots,2^d-1\}^d$ with $S^{(t)}_r\neq\emptyset$, and a rational point $(z,w,n)\in C^{(t)}_r$. Let
--   $$p(x)=\Bigl\|\frac{x-r}{2^d}\Bigr\|_2^2$$
--   be the secondary objective of the proof of Lemma 5. There are an absolute constant $C$ and a deterministic algorithm that returns
--
--   1. the value $\varphi=\Phi^{(t)}_r(z,w,n)$;
--   2. a rational dual pair $(a^\star,b^\star)\in D^{(t)}_r$ with $\varphi=\langle a^\star,(z,w)\rangle+b^\star n$;
--   3. pairwise distinct rational fiber vertices $(x_i,u_i)\in V^{(t)}_r$, at most $d+k+1$ of them, with positive rational multiplicities $\theta_i$, such that
--   $$\sum_i\theta_i(x_i,u_i)=(z,w),\qquad \sum_i\theta_i=n,\qquad \sum_i\theta_i f^{(t)}(x_i)=\varphi;$$
--   4. this representation is lexicographically optimal over all of $S^{(t)}_r$: every fractional representation $\theta'$ of $(z,w,n)$ by generators of $S^{(t)}_r$ whose cost is at most $\varphi$ satisfies $\sum_i\theta_ip(x_i)\le\sum_g\theta'_g\,p(g_x)$.
--
--   The total output length is at most $L^C$, and the algorithm runs within $2^{Cd^3}\cdot L^C$ steps, where $L$ is the length of the encoded input $(I,t,r,z,w,n)$. Its output is the encoding of $d$ and $k$ followed by the encoded triple.
--
--   This is the linear-programming part of the proof of Lemma 5 (p.35). The dual (3.1b) is solved by the ellipsoid method of Grötschel–Lovász–Schrijver, with the integer pricing of Lemma 29 as the strong separation oracle. A second run with the perturbed cost $f+\varepsilon p$ produces an optimal basic representation that minimizes $p$ among the minimum-cost representations. The remaining steps of Lemma 5, merging generators with equal integer coordinates and the parity bound $2^d$, take this output as input.
--
--   **Formalization Note.** The machine model, the encodings and the reading of $O(\cdot)$ are those of Lemma 5 (`Machine`, `RunsWithin`, `oracleBound`, `encOracle`). The output is prefixed by `encNat d ++ [3] ++ encNat k ++ [3]`, which is a prefix of the input, so that a subsequent machine can parse the generator list. The lexicographic optimality is stated against all real fractional representations on $S^{(t)}_r$, as in the proof ("minimizing the two objectives lexicographically over the finite LP is equivalent to doing so over all fractional representations on $S_r$").
-- source:
--   Jansen–Ohnesorge–Schumacher, A Constructive FPT Algorithm for Integer Cone Optimization with Convex Costs, arXiv:2609.31328 (preprint), proof of Lemma 5, Section B.1, pp.35–36 (the ellipsoid/GLS procedure with the Lemma 29 separation oracle, and the lexicographic perturbation $\tilde f=f+\varepsilon p$)

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_a4.hex_d1.Def_OnlineCRS_Combine_encNat
import Definitions.hex_d9.hex_2f.Def_OnlineCRS_Combine_encInt
import Definitions.hex_76.hex_57.Def_OnlineCRS_Combine_encRat
import Definitions.hex_bd.hex_d4.Def_OnlineCRS_Combine_encVec
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_f1.hex_74.Def_IntConeFPT_oracleBound3
import Definitions.hex_46.hex_bc.Def_IntConeFPT_Instance
import Definitions.hex_13.hex_0a.Def_IntConeFPT_Problem
import Definitions.hex_29.hex_6f.Def_IntConeFPT_Residue
import Definitions.hex_f5.hex_46.Def_IntConeFPT_Formulation

open OnlineCRS.Combine

namespace IntConeFPT

theorem lemma_5_lex_lp_d3 :
    ∃ C : ℕ, ∃ M : Machine, ∀ I : Instance, I.Valid →
      ∀ (t : Fin I.τ) (r : Residue I.d) (z : Fin I.d → ℚ) (w : Fin I.k → ℚ) (n : ℚ),
        (I.Sr t r).Nonempty →
        ((ratPair z w).1, (ratPair z w).2, (n : ℝ)) ∈ I.Cr t r →
        let inp := encLocal I t r ++ encVec z ++ encVec w ++ encRat n ++ [3]
        let p : (Fin I.d → ℝ) → ℝ := fun x => ∑ i, ((x i - ((r i : ℕ) : ℝ)) / 2 ^ I.d) ^ 2
        ∃ o : ℚ × ((Fin I.d → ℚ) × (Fin I.k → ℚ)) × ℚ × List ((Fin I.d → ℤ) × (Fin I.k → ℚ) × ℚ),
          ((o.1 : ℝ) : EReal) = I.Phi t r ((ratPair z w).1, (ratPair z w).2, (n : ℝ)) ∧
          (ratPair o.2.1.1 o.2.1.2, (o.2.2.1 : ℝ)) ∈ I.Dr t r ∧
          (o.1 : ℝ) = pairing (ratPair o.2.1.1 o.2.1.2) (ratPair z w) + (o.2.2.1 : ℝ) * n ∧
          o.2.2.2.length ≤ I.d + I.k + 1 ∧
          (o.2.2.2.map fun e => (e.1, e.2.1)).Nodup ∧
          (∀ e ∈ o.2.2.2, ratGen e.1 e.2.1 ∈ I.Vr t r ∧ 0 < e.2.2) ∧
          (o.2.2.2.map fun e => (e.2.2 : ℝ) • (ratGen e.1 e.2.1).toReal).sum = ratPair z w ∧
          (o.2.2.2.map fun e => (e.2.2 : ℝ)).sum = n ∧
          (o.2.2.2.map fun e => (e.2.2 : ℝ) * I.f t (fun i => (e.1 i : ℝ))).sum = o.1 ∧
          (∀ θ : Gen I.d I.k →₀ ℝ,
            IsFracRep (I.Sr t r) θ ((ratPair z w).1, (ratPair z w).2, (n : ℝ)) →
            fracCost (I.f t) θ ≤ o.1 →
            (o.2.2.2.map fun e => (e.2.2 : ℝ) * p (fun i => (e.1 i : ℝ))).sum ≤ fracCost p θ) ∧
          (encOracle o).length ≤ inp.length ^ C ∧
          RunsWithin M inp (encNat I.d ++ [3] ++ encNat I.k ++ [3] ++ encOracle o)
            (oracleBound3 C I.d inp.length) := by sorry

end IntConeFPT
