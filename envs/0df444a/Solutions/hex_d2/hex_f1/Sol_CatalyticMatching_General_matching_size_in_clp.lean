-- Prove2me | solution 1 for CatalyticMatching.General.matching_size_in_clp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:51:12.951051+00:00
-- url     : https://prove2.me/submissions/948bc727-b92a-4d28-b6d2-2f4bbd7e76e5

import Definitions.hex_93.hex_17.Def_CMatch_SZ

theorem solution : CatalyticMatching.General.InCLP CatalyticMatching.General.graphDomain
    CatalyticMatching.General.matchingSizeRelation :=
  CatalyticMatching.Impl.matching_size_final
