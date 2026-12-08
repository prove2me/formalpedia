-- Prove2me | Theorems.hex_17.hex_0c.Thm_Prove2MeEGHIndependence_link_path_independent
-- name    : Prove2MeEGHIndependence.link_path_independent
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:28:52.704837+00:00
-- url     : https://prove2.me/theorems/170cb27b-b605-575d-ac7d-65ac2b180ea8
-- title:
--   Erdős–Galvin–Hajnal tight link-path partition, relative independence
-- statement:
--   Assuming ZFC has a model, ZFC has both a model with and a model without a triple system on the first uncountable ordinal that has no uncountable independent set and omits the three-edge tight path on five distinct vertices. [Original paper](https://users.renyi.hu/~p_erdos/1975-24.pdf#page=49) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-galvin-hajnal-link-path-partition/PROOF.md) · [Independent written-proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-galvin-hajnal-link-path-partition/REVIEW.md)
-- source:
--   Paul Erdős, Fred Galvin and András Hajnal, On set-systems having large chromatic number and not containing prescribed subsystems (1975), Problem 8/E, Definition 10.3 and Diagram 4, https://users.renyi.hu/~p_erdos/1975-24.pdf#page=49

import Definitions.hex_02.hex_42.Def_Prove2MeEGHIndependence

open Prove2MeEGHIndependence

theorem Prove2MeEGHIndependence.link_path_independent :
    independentRelativeToZFC tightPathCounterexample := by sorry
