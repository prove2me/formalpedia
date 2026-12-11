-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.creutz_2x2_exact_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:23:42.906981+00:00
-- url     : https://prove2.me/submissions/6616ff2f-c17d-457b-8334-67e5872b9e59

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9
import Theorems.hex_f2.hex_98.Thm_Z2LgtPetzWilsonV2_creutz_ratio_exact_cancellation

open Z2LgtPetzWilsonV2

theorem solution (sigma muH muV gamma : Int) :
    creutzRatio sigma muH muV gamma 2 2 = sigma :=
  creutz_ratio_exact_cancellation sigma muH muV gamma 2 2
