-- Prove2me | Theorems.hex_44.hex_58.Thm_ProperEqExtensive_PPE_potential_pure_nash
-- name    : ProperEqExtensive.PPE.potential_pure_nash
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:26:52.933655+00:00
-- url     : https://prove2.me/theorems/44587798-1adf-52b7-8d08-b027ff89697e
-- title:
--   Potential extensive-form games have a pure Nash equilibrium (potential maximizer)
-- statement:
--   Let $\Gamma$ be an extensive-form game that is an exact potential game on pure strategies. That is, there is $\Phi$ on pure strategy profiles with
--
--   $$u_i(a,s_{-i})-u_i(s)=\Phi(a,s_{-i})-\Phi(s)$$
--
--   for every player $i$, pure profile $s$ and pure deviation $a\in S_i$, where pure strategies are the $0/1$ sequence-form strategies. Then $\Gamma$ has a pure Nash equilibrium: there is a pure profile $s$ with
--
--   $$u_i(a,s_{-i})\le u_i(s)\qquad\text{for all players } i \text{ and all } a\in S_i .$$
--
--   This is Monderer and Shapley's classical observation: a maximizer of the potential over the finite set of pure profiles is a pure Nash equilibrium. It is the starting point of the local-search (PLS) viewpoint on potential games used in Theorem 5.7. The pure proper equilibria of potential games are a refinement of this statement.
--
--   **Formalization Note** The potential hypothesis is `EFG.IsPotential`. Pure profiles are elements of `∀ i, ↥((Γ.T i).pure)`, and utilities are those of the induced normal-form game `Γ.toVGame.toNF`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 5 (Theorem 5.7, potential games, p. 14-15 / PDF pp. 16-17): exact potential games; Monderer-Shapley 1996.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.PPE

open ProperEqExtensive

theorem potential_pure_nash (Γ : EFG) (hΓ : Γ.IsPotential) :
    ∃ s : ∀ i, ↥((Γ.T i).pure), ∀ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) ≤ Γ.toVGame.toNF.u i s := by sorry

end ProperEqExtensive.PPE
