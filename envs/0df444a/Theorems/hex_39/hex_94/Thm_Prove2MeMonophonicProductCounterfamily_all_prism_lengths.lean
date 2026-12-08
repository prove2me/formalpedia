-- Prove2me | Theorems.hex_39.hex_94.Thm_Prove2MeMonophonicProductCounterfamily_all_prism_lengths
-- name    : Prove2MeMonophonicProductCounterfamily.all_prism_lengths
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:10.64067+00:00
-- url     : https://prove2.me/theorems/3994a26a-06b6-53b0-9e8c-7ca1e05dc1c3
-- title:
--   Exact independent monophonic color counts at every stated order
-- statement:
--   For every s≥3 there is a simple graph G on 15s vertices with independent monophonic chromatic number ceil(13s/2) and complement number 9s. Their product exceeds ((15s+1)/2)². [Original source](https://arxiv.org/html/2408.13494v2#S9) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/monophonic-product-nordhaus-gaddum/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/monophonic-product-nordhaus-gaddum/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/monophonic-product-nordhaus-gaddum/FORMALIZATION.md)
-- source:
--   Chandran, Di Stefano, Haritha, Thomas and Tuite, Conjecture 9.3, independent monophonic product, https://arxiv.org/html/2408.13494v2#S9

import Definitions.hex_04.hex_7b.Def_Prove2MeMonophonicProductCounterfamily

open Prove2MeMonophonicProductCounterfamily

open scoped BigOperators

theorem Prove2MeMonophonicProductCounterfamily.all_prism_lengths (s : ℕ) (hs : 3 ≤ s) :
    ∃ G : SimpleGraph (Fin (15*s)),
      monophonic G = (13*s+1)/2 ∧ monophonic Gᶜ = 9*s ∧
      (15*s+1)^2 < 4 * monophonic G * monophonic Gᶜ := by sorry
