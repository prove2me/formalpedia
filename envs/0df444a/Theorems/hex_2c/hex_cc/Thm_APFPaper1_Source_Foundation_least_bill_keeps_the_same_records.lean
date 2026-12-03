-- Prove2me | Theorems.hex_2c.hex_cc.Thm_APFPaper1_Source_Foundation_least_bill_keeps_the_same_records
-- name    : APFPaper1.Source.Foundation.least_bill_keeps_the_same_records
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-02T23:53:31.793261+00:00
-- url     : https://prove2.me/theorems/2ccc07b4-4dd5-5421-9518-6905bba43606
-- title:
--   A server matching the minimum bill keeps the same records
-- statement:
--   Fix a finite family in one context and an exact drawer that serves every member and draws no tested distinction outside the family. Suppose that for every record a protocol keeps, it serves a nonempty family of tested distinctions for which every server must keep that record. Each protocol’s calibrated whole bill is the same positive unit price times its number of distinct kept records. Then any protocol serving the original family with a bill at most that of the exact drawer maintains precisely the same records. Under the original B06 clauses this comparison applies to the occupied protocol on its entire carried family and to each part’s own exact drawer.
-- source:
--   ['Theorems.Thm_APFPaper1_the_other_inputs_against_the_one_item:209; USB pullbacks v58 batch B; SHA-256 546a6efb0f5ba24ca41b2ee54fc27ec8bc384f3dced83306334a76224e7cf1fb']

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Data.Finset.Card
set_option autoImplicit false
open APFOccupantScore.APFPaper1.Source APFOccupantScore.APFPaper5.K1
universe apfNative_u_1 apfNative_u_2 apfNative_u_3 apfNative_u_4

theorem APFPaper1.Source.Foundation.least_bill_keeps_the_same_records :
∀ {D : Type apfNative_u_1} {P : Type apfNative_u_2} {R : Type apfNative_u_3} {Record : Type apfNative_u_4}
  (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set.{apfNative_u_4} Record)
  (sufficient : P → Set.{apfNative_u_4} Record → D → Prop) (usesToRealize : P → D → Set.{apfNative_u_4} Record → Prop)
  (tested : D → Prop) (kept : P → Finset.{apfNative_u_4} Record) (eps : Real)
  (hdrawn :
    ∀ (p : P) (r : Record), r ∈ maintained p → ∃ S : Finset D, S.Nonempty ∧ (∀ d ∈ S, tested d) ∧
    SourceServes maintained sufficient usesToRealize p S ∧
    r ∈ sourceNeeds maintained sufficient usesToRealize S)
  (hbill :
    (∀ p : P, maintained p = (↑(kept p) : Set Record)) ∧
    ∀ p : P, (calibration (wholeResource p) : ℝ) = eps * ((kept p).card : ℝ))
  (heps : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) eps)
  (p q : P) (S : Finset.{apfNative_u_1} D)
  (hp :
    @APFOccupantScore.APFPaper1.Source.DrawsExactly.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
      usesToRealize tested p S)
  (hq :
    @APFOccupantScore.APFPaper5.K1.SourceServes.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
      usesToRealize q S)
  (hle :
    @LE.le.{0} Real Real.instLE (NNReal.toReal (calibration (wholeResource q)))
      (NNReal.toReal (calibration (wholeResource p)))),
  @Eq.{apfNative_u_4 + 1} (Set.{apfNative_u_4} Record) (maintained q) (maintained p) := by sorry
