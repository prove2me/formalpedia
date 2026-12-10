-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t15_sylvester_exponent_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:58:41.154614+00:00
-- url     : https://prove2.me/submissions/23beef06-0c30-402e-8517-538cf41fccfb

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution (k j : Nat) :
    binom (k + 1) (j + 1) = binom k j + binom k (j + 1) := rfl
