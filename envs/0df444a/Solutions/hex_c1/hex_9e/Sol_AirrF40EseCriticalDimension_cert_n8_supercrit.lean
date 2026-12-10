-- Prove2me | solution 1 for AirrF40EseCriticalDimension.cert_n8_supercrit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:51:01.676728+00:00
-- url     : https://prove2.me/submissions/b6901cf1-ed6a-49fc-b331-3a2d45db8c6e

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem solution    : isValidEvenPstSpec [1, 11, 13, 15] = true := rfl
