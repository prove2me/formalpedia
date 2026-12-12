-- Prove2me | solution 2 for IsingPottsLadderV4.cert_potts_antiferro_contrast
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:49:15.678794+00:00
-- url     : https://prove2.me/submissions/f7066318-cfbc-4ac3-ba27-e8e4ee62196e

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution :
    qLt ⟨1, 2, by decide⟩ ⟨9, 11, by decide⟩ ∧
    qLt ⟨9, 21, by decide⟩ ⟨1, 2, by decide⟩ ∧
    qLt ⟨9, 31, by decide⟩ ⟨1, 3, by decide⟩ ∧
    qLt ⟨9, 41, by decide⟩ ⟨1, 4, by decide⟩ := by
  decide
