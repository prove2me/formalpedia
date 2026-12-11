-- Prove2me | solution 1 for SymanzikConfinementCerts.incidence_counts_verified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:23:56.950053+00:00
-- url     : https://prove2.me/submissions/a22fe2f2-a08b-4b8e-9b37-e88dc4d9648c

import Definitions.hex_f8.hex_b4.Def_SymanzikConfinementCerts_8SYSQ0

open SymanzikConfinementCerts

theorem solution :
    -- d = 3: N_P = 4, N_R = 12; d = 4: N_P = 6, N_R = 18; exact double-counting 6*d*(d-1) = d*N_R
    (2 * (3 - 1) == 4) && (6 * (3 - 1) == 12) &&
    (2 * (4 - 1) == 6) && (6 * (4 - 1) == 18) &&
    (6 * 3 * 2 == 3 * 12) && (6 * 4 * 3 == 4 * 18) = true := rfl
