-- Prove2me | Theorems.hex_1e.hex_52.Thm_RobustMarkovAssort_Duality_claim_2
-- name    : RobustMarkovAssort.Duality.claim_2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-10-29T23:17:18.282117+00:00
-- url     : https://prove2.me/theorems/1e52b9f4-445e-4839-9ea0-73de61c09593
-- title:
--   Claim 2 — unique fixed point of the general mapping
-- statement:
--   Under the standing Assumptions 3–6, all row minima in (4) exist for every real vector. The resulting mapping f_i(v)=max(r_i,min_u rowExpression_i(u,v)) has exactly one fixed point.
--
--   Differences from the source:
--   - encoding: products numbered 1 through n and arbitrary subsets of N → products Fin n and assortments Finset (Fin n); reason: the index shift is a bijection and every subset is represented
--   - generalization: a finite universe of products → n may also be zero; reason: the empty universe has one empty vector and one assortment, all revenues are zero, and every claimed extremum and fixed point exists uniquely there
--   - reading: uncertainty sets of possible model parameters → each parameter set is explicitly nonempty; reason: a possible-parameter set is read as containing at least one scenario, consistent with the choice of u0 on page 19
--   - reading: equivalent optimization programs with nested minima in Assumptions 5 and 6 → equal attained least objective values with inner weight minima defined on the relational feasible domain; reason: this makes optimal-value equivalence explicit without requiring pointwise simultaneous optimizers; missing row minima do not receive defaults
--   - encoding: the displayed mapping is defined on all real vectors and has a unique fixed point → existence of its row-minimum map on every real vector and a unique fixed point of the componentwise maximum; reason: the map is pinned to the actual attained minima in the conclusion rather than assuming their existence
-- source:
--   Désir, Goyal, Jiang, Xie and Zhang, Robust Assortment Optimization Under the Markov Chain Choice Model, Operations Research (2023), DOI 10.1287/opre.2022.2420; canonical artifact PDF/printed p. 19, Claim 2

import Definitions.hex_35.hex_71.Def_RobustMarkovAssort_Duality_GeneralPrograms

namespace RobustMarkovAssort.Duality

theorem claim_2 {n : ℕ} {α : Type*} (G : GeneralModel n α)
    (h3 : Assumption3 G) (h4 : Assumption4 G)
    (h5 : Assumption5 G) (h6 : Assumption6 G) :
    ∃ m : Vec n → Vec n, (∀ v i, RowMin G v i (m v i)) ∧
      ∃! v : Vec n, fixedMap G.r m v = v := by sorry

end RobustMarkovAssort.Duality
