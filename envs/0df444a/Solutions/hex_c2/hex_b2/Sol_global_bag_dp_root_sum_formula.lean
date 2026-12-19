-- Prove2me | solution 1 for global_bag_dp_root_sum_formula
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-19T01:15:30.537802+00:00
-- url     : https://prove2.me/submissions/ff958f91-7e70-4d75-a005-bb5f978cf618

import Definitions.hex_69.hex_65.Def_P06_GlobalBagDP

open scoped BigOperators

/-- Public theorem: the canonical selector-elimination tree represents the
product of the per-clause factors at the native substitution. -/
theorem global_bag_dp_root_sum_formula
    {R : Type*} [CommRing R] {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ v, z v = -(x v * x v + x v))
    (occ : C → List (V × Bool)) (clauses : List C)
    (hnd : clauses.Nodup) (hcomplete : clauses.toFinset = Finset.univ) :
    (∑ s : C → Bool,
      IncidenceIPS.tensorRepresent x
        (P06GlobalBagDP.eval x z (P06GlobalBagDP.formulaTree occ clauses) s)) =
      ∏ c : C,
        (1 + P06GlobalBagDP.clauseLiteralPolynomial x (occ c)) := by
  exact P06GlobalBagDP.root_sum_formula x z hz occ clauses hnd hcomplete

/-- Contract root declaration required by the package publisher. -/
theorem solution
    {R : Type*} [CommRing R] {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ v, z v = -(x v * x v + x v))
    (occ : C → List (V × Bool)) (clauses : List C)
    (hnd : clauses.Nodup) (hcomplete : clauses.toFinset = Finset.univ) :
    (∑ s : C → Bool,
      IncidenceIPS.tensorRepresent x
        (P06GlobalBagDP.eval x z (P06GlobalBagDP.formulaTree occ clauses) s)) =
      ∏ c : C,
        (1 + P06GlobalBagDP.clauseLiteralPolynomial x (occ c)) := by
  exact global_bag_dp_root_sum_formula x z hz occ clauses hnd hcomplete

#check _root_.solution
#print axioms _root_.solution
