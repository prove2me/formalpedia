-- Prove2me | solution 1 for explicit_ordinary_ips_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-19T01:57:26.351774+00:00
-- url     : https://prove2.me/submissions/c401d20d-96f0-4f94-bc87-5e3180794602

import Definitions.hex_e4.hex_99.Def_P06_GlobalBagIPSCoeffs

open scoped BigOperators

/-- Explicit ordinary IPS coefficients extracted from the ideal membership of
clause-failure polynomials and Boolean axioms. -/
theorem explicit_ordinary_ips_coefficients
    {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (occ : C → List (Fin n × Bool)) (clauses : List C)
    (hnd : clauses.Nodup) (hcomplete : clauses.toFinset = Finset.univ)
    (hunsat : P06GlobalBagIPS.Unsat occ clauses) :
    ∃ (src : C → P06GlobalBagIPS.Poly n)
      (boolC : Fin n → P06GlobalBagIPS.Poly n),
      1 = (∑ c : C, src c * P06GlobalBagIPS.clauseFailure occ c) +
        ∑ i : Fin n, boolC i *
          ((MvPolynomial.X i : P06GlobalBagIPS.Poly n) ^ 2 + MvPolynomial.X i) := by
  simpa [P06GlobalBagIPSCoeffs.boolGen] using
    P06GlobalBagIPSCoeffs.explicit_ordinary_ips_coefficients
      occ clauses hnd hcomplete hunsat

/-- Contract root declaration required by the package publisher. -/
theorem solution
    {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (occ : C → List (Fin n × Bool)) (clauses : List C)
    (hnd : clauses.Nodup) (hcomplete : clauses.toFinset = Finset.univ)
    (hunsat : P06GlobalBagIPS.Unsat occ clauses) :
    ∃ (src : C → P06GlobalBagIPS.Poly n)
      (boolC : Fin n → P06GlobalBagIPS.Poly n),
      1 = (∑ c : C, src c * P06GlobalBagIPS.clauseFailure occ c) +
        ∑ i : Fin n, boolC i *
          ((MvPolynomial.X i : P06GlobalBagIPS.Poly n) ^ 2 + MvPolynomial.X i) := by
  exact explicit_ordinary_ips_coefficients
    occ clauses hnd hcomplete hunsat

#check _root_.solution
#print axioms _root_.solution
