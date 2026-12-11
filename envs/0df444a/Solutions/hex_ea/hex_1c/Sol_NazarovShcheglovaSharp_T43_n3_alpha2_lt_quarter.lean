-- Prove2me | solution 1 for NazarovShcheglovaSharp.T43_n3_alpha2_lt_quarter
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:28:39.546943+00:00
-- url     : https://prove2.me/submissions/0ef2f19d-eda1-4ee6-8eba-8887a0f72239

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution :
    935 * 923 * 1350 < 903 * 1609 * 567 + 10957 * 28000 + 36288000 := by
  omega
