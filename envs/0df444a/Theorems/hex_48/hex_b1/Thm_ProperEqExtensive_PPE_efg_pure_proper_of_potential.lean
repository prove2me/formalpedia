-- Prove2me | Theorems.hex_48.hex_b1.Thm_ProperEqExtensive_PPE_efg_pure_proper_of_potential
-- name    : ProperEqExtensive.PPE.efg_pure_proper_of_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:54:47.623195+00:00
-- url     : https://prove2.me/theorems/48b18813-568a-5b7f-a885-5082a28e0dd9
-- title:
--   Potential extensive-form games have a pure normal-form proper equilibrium
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form whose induced normal-form game is an exact potential game. That is, there is a potential $\Phi$ on profiles of pure strategies (the pure sequence-form strategies $s_i\in S_i\subset\{0,1\}^{\Sigma_i}$) such that every unilateral deviation changes the deviator's utility exactly as it changes $\Phi$. Then $\Gamma$ has a normal-form proper equilibrium that is **pure**: there are pure sequence-form strategies $s^\ast_i\in S_i$ with
--
--   $$x^\ast=(s^\ast_1,\dots,s^\ast_n)\ \text{a normal-form proper equilibrium of }\Gamma.$$
--
--   This is the existence statement underlying part (3) of Theorem 5.7, that computing a normal-form proper equilibrium of a potential extensive-form game is in PLS. Since a pure proper equilibrium exists, the output of the search problem can be an exact $0/1$ sequence-form profile.
--
--   **Formalization Note** The potential hypothesis is `EFG.IsPotential` and normal-form proper equilibria are `EFG.IsNFProperEqPoint`, both from `Def_ProperEqExtensive_Seq`. Pure strategies are the elements of the finite set `(Γ.T i).pure`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3) and its proof, p. 15–16 (PDF p. 17–18), combined with Anagnostides et al. 2025 (arXiv:2511.03968, Theorem 4.2) on pure proper equilibria of potential games; Definition 2.5 and §2.1.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.PPE

open ProperEqExtensive

theorem efg_pure_proper_of_potential (Γ : EFG) (hpot : Γ.IsPotential) :
    ∃ s : ∀ i, ↥((Γ.T i).pure), Γ.IsNFProperEqPoint (fun i => (s i : Fin (Γ.T i).m → ℝ)) := by sorry

end ProperEqExtensive.PPE
