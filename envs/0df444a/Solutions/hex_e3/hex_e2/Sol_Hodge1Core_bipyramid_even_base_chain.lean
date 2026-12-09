-- Prove2me | solution 1 for Hodge1Core.bipyramid_even_base_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:22:31.741202+00:00
-- url     : https://prove2.me/submissions/99247c63-4780-4995-8198-0deec36124dd

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (m : Nat) :
    2 * pellW m ∣ 6 * pellW m := by
  refine ⟨3, ?_⟩
  omega
