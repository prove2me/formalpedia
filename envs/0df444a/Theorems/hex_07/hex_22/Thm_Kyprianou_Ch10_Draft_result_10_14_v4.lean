-- Prove2me | Theorems.hex_07.hex_22.Thm_Kyprianou_Ch10_Draft_result_10_14_v4
-- name    : Kyprianou.Ch10.Draft.result_10_14_v4
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T12:53:38.755753+00:00
-- url     : https://prove2.me/theorems/0722d7b9-c32c-5d2f-b71c-697c43df40fe
-- title:
--   Lemma 10.14 of Kyprianou (2006), Chapter 10: the faithful source type with the pinned filtrations and the almost-sure right-continuity under the tilted law
-- statement:
--   The faithful reading of Lemma 10.14 of Kyprianou (2006), Chapter 10, with two documented guards.
--
--   The hypothesis block and the conclusion are copied VERBATIM from the source type StageDConditioning.lemma10_14_source_type of the certificate certLemma10_14, with the sample spaces quantified over Type, which is the quantifier of the certificate itself. Two clauses are inserted between them, and each is a guard that the source type does not carry, so this card is the GUARDED reading of the obligation and not the printed lemma.
--
--   FIRST GUARD, the pinned filtrations. The source type states the tilt identity on the sets measurable in the candidate law own filtration, which leaves the filtration free. The repaired card Kyprianou.Ch10.Round21.result_10_14_v3 states it on the natural past instead, without recording the difference. The pinning, one equation per law per time, is the bridge between the two readings, and it is what the h-transform law of the book has by construction: the conditioned law of a positive-mass CSBP is filtered by the natural past.
--
--   SECOND GUARD, the almost-sure right-continuity of the population under the tilted law. It cannot be discharged from HasCadlagPaths Y, which gives right-continuity almost surely under the ORIGINAL law, because the conditioned law is not known to be absolutely continuous with respect to it.
--
--   The two path-measure equalities are then the Proved donor Kyprianou.Ch10.Round21.result_10_14_v3, applied after the pinning translates the tilt identity from the candidate law own filtration to the natural past. No new mathematics: the content of the closure is the interface of the donor plus one equation per law per time.
--
--   The published parent Kyprianou.Ch10.Draft.result_10_14 (8076d112-3818-4620-9b51-943b4a9ac963) is NEITHER discharged NOR retired: it carries neither guard, and it remains the record of the unguarded obligation. The deviation is recorded in this statement and in the round thirty-one mission comment.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty-one guarded Lemma 10.14 with the pinned filtrations and the almost-sure right-continuity under the tilted law

import Definitions.hex_bb.hex_dc.Def_Kyprianou_Ch10_Round31

set_option autoImplicit false

theorem Kyprianou.Ch10.Draft.result_10_14_v4 :
    ∀ (ΩX ΩY : Type) [MeasurableSpace ΩX] [MeasurableSpace ΩY]
      (X : Levy.PositiveJumpPaths ΩX) (Y : CSBPRaw ΩY) (T : Mechanism.Parameters)
      (XC : Time → Conditioning.CandidateLaw ΩX) (YC : Time → Conditioning.CandidateLaw ΩY),
      Kyprianou.Ch10.Round31.certLemma10_14_pinned X Y T XC YC := by
  sorry
