-- Prove2me | Theorems.hex_0d.hex_57.Thm_P06CnfExactCoverTheorem
-- name    : P06CnfExactCoverTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T01:21:15.664652+00:00
-- url     : https://prove2.me/theorems/0d576601-ee96-525b-8fe1-da1901cd55ee
-- title:
--   Exact-cover equivalence for full IPS joint total degree on an explicit CNF family
-- statement:
--   For every integer q≥1 and indexed family of 3-element subsets of a 3q-element universe, consider the explicit F₂ CNF constructed in the definition. The CNF is unsatisfiable. Its numbered clause sources are exactly the violation polynomials of its displayed clauses, and its numbered Boolean sources are x²+x. It has a full, possibly nonlinear IPS certificate of joint total degree at most q+2 in formula variables and source placeholders if and only if the original family has an exact cover. This statement does not assert a machine-running-time bound, NP-hardness, or a result for arbitrary CNFs.
-- source:
--   P06 campaign chair event 2026-12-10 15:15:45 UTC, fixed GitLab archive revision bb4c0848838f3cf0f379cce05b86de734fa89cce; independently reconstructed Lean proof.

import Definitions.hex_67.hex_db.Def_P06CnfExactCover

theorem P06CnfExactCoverTheorem {q m : ℕ} (hq : 1 ≤ q)
    (triples : Fin m → Fin 3 → TwelveSeats.IPSCnfBridge.U q)
    (hinj : ∀ t, Function.Injective (triples t)) :
    (TwelveSeats.IPSNumberedCertificate.HasNumberedCertificate triples ↔
      X3CCountingAux.HasExactCover (TwelveSeats.IPSCnfUpper.tripleSets triples)) ∧
    ((TwelveSeats.IPSCnfUpper.allSlots q m).map
      (TwelveSeats.IPSCnfUpper.slotClause triples) =
        TwelveSeats.IPSCnfEncoding.encode q m triples) ∧
    (∀ s : TwelveSeats.IPSGroupedCertificate.Slot
        (Fin (TwelveSeats.IPSCoverUpper.N (TwelveSeats.IPSCnfBridge.W q)))
        (TwelveSeats.IPSFullCertificate.Rule m),
      TwelveSeats.IPSNumberedCertificate.numberedFullImages triples
        (TwelveSeats.IPSFullCertificate.sourceEmbedding s) =
      TwelveSeats.IPSCnfEncoding.clauseViolation
        (TwelveSeats.IPSCnfUpper.slotClause triples s)) ∧
    (∀ v : TwelveSeats.IPSFullCertificate.BaseVar q,
      TwelveSeats.IPSNumberedCertificate.numberedFullImages triples
        (.inl (.inr (.inr v))) =
      MvPolynomial.X (TwelveSeats.IPSNumberedCertificate.number q v)^2 +
        MvPolynomial.X (TwelveSeats.IPSNumberedCertificate.number q v)) ∧
    ¬ ∃ a : ℕ → ZMod 2,
      ∀ cl ∈ TwelveSeats.IPSCnfEncoding.encode q m triples,
        ∃ l ∈ cl, TwelveSeats.IPSCnfUnsat.LiteralHolds a l := by sorry
