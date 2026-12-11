-- Prove2me | solution 2 for AllRLorentzKKTHamming.krawtchouk_period3_two_thirds_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:47:37.236337+00:00
-- url     : https://prove2.me/submissions/fc85743a-ef74-42b0-a631-4f9fbc5eb11a

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution :
    3 * ((2 : Int) ^ 2) = 2 * (2 ^ 2 + (-1) ^ 2 + (-1) ^ 2) := by decide
