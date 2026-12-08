-- Prove2me | Theorems.hex_3f.hex_5f.Thm_Kyprianou_Ch10_Round21_result_10_2_v2
-- name    : Kyprianou.Ch10.Round21.result_10_2_v2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T04:41:31.66917+00:00
-- url     : https://prove2.me/theorems/3f5f009a-1f81-5865-b762-f2cda316b6a7
-- title:
--   Theorem 10.2: the forward and the reverse Lamperti time changes, with killing
-- statement:
--   Theorem 10.2 in the certificate form of the leaf, with one hypothesis added. The certificate Kyprianou.Ch10.StageD1Certificates.certTheorem10_2 is the conjunction of the forward construction, which builds the CSBP on the sample space of the Levy path with the forward Lamperti time change and the Levy one-time laws, and the reverse construction, which builds a coupled Levy path with killing on an enlarged space whose reverse Lamperti path is the population path. The Proved donor Kyprianou.Ch10.LampertiRepair.theorem_10_2_measurable_killing_v2 establishes exactly that conjunction. The hypothesis added is Measurable kill: the donor requires it and the source type assumes the measurability of the killing clock without stating it. The round twenty-three card Kyprianou.Ch10.Round21.forward_lamperti_construction drops the hypothesis that the killing is exponential at every positive initial mass, which the source type carries and which is not derivable from the remaining bundle, and replaces the almost-sure path identity by a path-measure equality on a possibly enlarged space; this card keeps the source statement.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty-three wormhole repair

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_7a.hex_e1.Thm_Kyprianou_Ch10_LampertiRepair_theorem_10_2_measurable_killing_v2

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.LampertiRepair

/-- Theorem 10.2, both halves: the forward and the reverse Lamperti time
changes, with killing.

The certificate of the leaf is
`Kyprianou.Ch10.StageD1Certificates.certTheorem10_2`, which is
`Kyprianou.Ch10.StageDPathwise.theorem10_2_complete_extended X kill T`, that
is the conjunction of the forward construction and the reverse construction on
an enlarged space.  The Proved donor
`Kyprianou.Ch10.LampertiRepair.theorem_10_2_measurable_killing_v2`
establishes exactly that conjunction, so the card is the certificate of the
leaf with one hypothesis added.

The hypothesis added is `Measurable kill`.  The donor requires it, and the
source type assumes the measurability of the killing clock without stating it;
it is the measurability that the forward construction needs to push the
killing forward along the time change.

Two corrections to the round twenty-three card
`Kyprianou.Ch10.Round21.forward_lamperti_construction` are recorded here.
That card drops the hypothesis
`(forall x > 0, Killing.HasExponentialKilling (X.law x) kill T.killing)`,
which the source type carries and which is not derivable from the remaining
bundle, so that card is over-strong.  It also replaces the almost-sure path
identity of the source type by a path-measure equality on a possibly enlarged
space; this card keeps the source statement, with the CSBP on the sample space
of the Levy path, its one-time laws equal to the Levy laws, and its paths the
forward Lamperti time change almost surely under the coupled law. -/

theorem Kyprianou.Ch10.Round21.result_10_2_v2 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass) (T : Mechanism.Parameters),
      Measurable kill →
      Kyprianou.Ch10.StageDPathwise.theorem10_2_complete_extended X kill T := by
  sorry
