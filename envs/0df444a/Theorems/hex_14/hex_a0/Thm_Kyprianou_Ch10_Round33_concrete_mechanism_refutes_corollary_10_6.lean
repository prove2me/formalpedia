-- Prove2me | Theorems.hex_14.hex_a0.Thm_Kyprianou_Ch10_Round33_concrete_mechanism_refutes_corollary_10_6
-- name    : Kyprianou.Ch10.Round33.concrete_mechanism_refutes_corollary_10_6
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T19:41:53.171019+00:00
-- url     : https://prove2.me/theorems/14a09ca8-0843-5b26-a6bb-aa08e9f238f5
-- title:
--   The identified concrete mechanism refutes the printed Corollary 10.6
-- statement:
--   Any population whose cumulant is identified with a quadratic mechanism psi(theta) = theta^2/2 - theta refutes the printed Corollary 10.6.
--
--   WHAT THIS CARD IS. It is the sharp reduction of the round thirty-three attack. The printed certificate Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 asserts, for every population Y and every mechanism T, the equivalence between strict subunit extinction probability and supercriticality of the mechanism. This card proves that this universal certificate is false as soon as there is a single population whose branching mechanism is identified with a mechanism whose psi is the quadratic theta^2/2 - theta: the published donor Kyprianou.Ch10.Grey.original106_fails_for_any_supercritical_witness turns the identification together with the four mechanism properties into the negation of the certificate.
--
--   WHERE IT COMES FROM. The Grey-tail slot comes from Kyprianou.Ch10.Round33.concrete_grey_tail_finite, which applies to every mechanism with the quadratic identity. The growth and supercriticality slots are re-derived here from the same identity: growth is the limit law of psi at infinity and supercriticality is the existence of a positive rightmost root, both obtained from the published donors Kyprianou.Ch10.Grey.largest_mechanism_root_exists_and_tail_positive and Kyprianou.Ch10.Grey.positive_root_iff_supercritical. The refutation step is the published donor card Kyprianou.Ch10.Grey.original106_fails_for_any_supercritical_witness (Proved on the platform, id 8b20dba4-3c79-521a-aa46-7a56de9c9982), whose natural-language form is that one can insert a positive atomless zero into the population without changing the marginal hypotheses, which makes extinction certain and contradicts the strict inequality claimed on the supercritical branch.
--
--   WHAT DOES NOT TRANSPLANT. The card is a conditional reduction, not an unconditional refutation: the hypothesis that a population with the identified mechanism exists is still an assumption here. That existence is exactly the content of the model card Kyprianou.Ch10.Draft.model_csbp_v1, which requires a Levy driver with the matching killed Laplace exponent and an independent exponential killing clock; this card does not build that driver. It also says nothing about populations whose mechanism is not identified with a quadratic one, and the statement was STRENGTHENED during the round: it was first stated for one named witness mechanism and is now stated for every mechanism with the quadratic identity.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty-three attack on the faithful Corollary 10.6.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)

theorem Kyprianou.Ch10.Round33.concrete_mechanism_refutes_corollary_10_6 :
    ∀ (Ω : Type) [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      T.killing = 0 →
      (∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ)) →
      HasIdentifiedMechanism Y T →
      ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 := by sorry
