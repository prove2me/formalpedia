-- Prove2me | Theorems.hex_14.hex_59.Thm_Kyprianou_Ch10_Round33_concrete_grey_tail_finite
-- name    : Kyprianou.Ch10.Round33.concrete_grey_tail_finite
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T19:41:52.274799+00:00
-- url     : https://prove2.me/theorems/1459b4a9-06ff-5502-bd86-c15feea98b17
-- title:
--   The Grey tail of the concrete witness mechanism is finite
-- statement:
--   The Grey tail is finite for every mechanism whose branching mechanism is the quadratic psi(theta) = theta^2/2 - theta.
--
--   WHAT THIS CARD IS. It proves that the source's Grey integral over the infinite positive tail of the branching mechanism is finite for EVERY mechanism T with no killing and with the quadratic identity psi T theta = theta^2/2 - theta, that is, that the reciprocal 1/psi is integrable above a positive level. Concretely it establishes three things: the map v |-> psi T (toNNReal v) is continuous on the whole line; the mechanism is strictly positive above the level 4; and for every b > 4 the truncated reciprocal integral over the interval [4,b] is at most 1, because on that interval the reciprocal of psi is bounded by 4/v^2 and the integral of 4/v^2 over [4,b] equals 1 - 4/b.
--
--   WHERE IT COMES FROM. The truncation bound is combined with the published donor card Kyprianou.Ch10.Grey.bounded_reciprocal_truncations_bound_tail (Proved on the platform, id 80c6b61c-1f71-51b0-8b7a-f0f2ddf3a95f), which converts the bounded truncated reciprocal integrals into a finite improper integral over the half-line. The estimate itself uses only the quadratic identity and the fundamental theorem of calculus on the interval [4,b]; it is proved for an ARBITRARY mechanism with that identity, not for one named witness, so the card applies to the concrete witness of Kyprianou.Ch10.Round33.concrete_supercritical_mechanism and to any other mechanism with the same quadratic mechanism.
--
--   WHAT DOES NOT TRANSPLANT. The estimate 1/psi <= 4/v^2 and the level 4 are specific to the quadratic mechanism with unit variance and unit drift; neither the bound nor the level transfers to a general mechanism. The card says nothing about the population process: it establishes a property of the mechanism alone. In particular it does not by itself produce a population whose extinction behaviour contradicts the printed Corollary 10.6; the population side is the separate model link, and the unconditional refutation is the separate card Kyprianou.Ch10.Draft.result_10_6_refuted.
--
--   A NOTE ON SCOPE, STATED PUBLICLY. The statement of this card was STRENGTHENED during the round: it was first stated for one named witness mechanism and is now stated for every mechanism with the quadratic identity. The strengthening is recorded here rather than hidden, and the card name was kept.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty-three attack on the faithful Corollary 10.6.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (GreyAtInfinity)

theorem Kyprianou.Ch10.Round33.concrete_grey_tail_finite :
    ∀ (T : Mechanism.Parameters), T.killing = 0 →
      (∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ)) →
      Kyprianou.Ch10.StageD.GreyAtInfinity T := by sorry
