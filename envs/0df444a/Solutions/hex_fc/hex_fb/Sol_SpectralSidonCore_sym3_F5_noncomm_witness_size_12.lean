-- Prove2me | solution 1 for SpectralSidonCore.sym3_F5_noncomm_witness_size_12
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:10:29.351821+00:00
-- url     : https://prove2.me/submissions/aa859387-815c-49af-a8a2-ae1ae8e71ce2

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution :
    allPairsDistinctSym3 5
      [[0, 0, 2, 3, 4, 2], [0, 0, 3, 1, 0, 0], [0, 3, 4, 1, 4, 1], [0, 4, 2, 0, 4, 0],
       [1, 0, 2, 0, 1, 2], [1, 2, 3, 1, 3, 4], [2, 1, 1, 4, 0, 3], [2, 1, 4, 3, 3, 2],
       [2, 2, 3, 1, 1, 0], [4, 0, 1, 4, 4, 3], [4, 1, 2, 1, 4, 3], [4, 4, 0, 1, 0, 1]] = true := by
  decide
