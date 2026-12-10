-- Prove2me | solution 1 for AirrF40EseCriticalDimension.cert_n11_supercrit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:51:35.684014+00:00
-- url     : https://prove2.me/submissions/5a5cd7c8-f7e8-43ab-971d-0ec9ac11bf58

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem solution   : isValidOddPstSpec  [1, 100, 101, 102, 103] = true := rfl
