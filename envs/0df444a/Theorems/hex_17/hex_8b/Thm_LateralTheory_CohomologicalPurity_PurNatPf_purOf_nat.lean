-- Prove2me | Theorems.hex_17.hex_8b.Thm_LateralTheory_CohomologicalPurity_PurNatPf_purOf_nat
-- name    : LateralTheory.CohomologicalPurity.PurNatPf.purOf_nat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:40:14.002641+00:00
-- url     : https://prove2.me/theorems/178b0a50-82c1-5c43-8675-9d534e84857a
-- title:
--   Pur Nat Pf: pur Of nat
-- statement:
--   The Pur Nat Pf construction uses the pur Of nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurNatPf.lean#L81-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurNatPf.lean#L81-L117

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_62.hex_85.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurNatPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurNatPf
open PurPf

theorem LateralTheory.CohomologicalPurity.PurNatPf.purOf_nat (hN : DivisorNaturality) {d : ℕ} (hC : IsCl d (fcl d)) {P' P : SP d} (φ : P'.Hom P) (t : Tube P) (t' : Tube P')
    (b : t'.E ⟶ t.E) (hb : b ≫ t.π = t'.π ≫ sch.map φ.f) (q : ℕ) [NeZero q] (hq : IsUnit (q : Γ(P.X, ⊤)))
    (n i : ℤ) (x : Ht q (sch.obj P.Z) n i) :
    Hs.pull q (opnMap φ.f _ _ φ.le) _ _ (purOf t q hq n i x) =
      purOf t' q (unit_of φ q hq) n i (pull _ (sch.map φ.g) _ _ x) := by sorry
