-- Prove2me | solution 1 for ThreePrimes.threePrimes
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:38:25.343837+00:00
-- url     : https://prove2.me/submissions/b2790a4b-a930-47b3-86e2-46d912238a4b

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction
import Definitions.hex_80.hex_d5.Def_TP_ThreePrimes_PNT
import Theorems.hex_06.hex_2c.Thm_ThreePrimes_threePrimes_of_R_lower
import Theorems.hex_1c.hex_d6.Thm_ThreePrimes_R_lower_of_PNT
import Theorems.hex_66.hex_41.Thm_ThreePrimes_pnt

section
open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical

namespace ThreePrimes

end ThreePrimes

namespace ThreePrimes

end ThreePrimes

namespace ThreePrimes

/-- **Vinogradov's three-primes theorem**, assuming the prime number theorem with a
log-power error term: every sufficiently large odd number is a sum of three primes. -/
theorem threePrimes_of_PNT (hPNT : PNTStatement) : ThreePrimesStatement :=
  threePrimes_of_R_lower (R_lower_of_PNT hPNT)

end ThreePrimes
end

open ThreePrimes
theorem solution : ThreePrimesStatement :=
  threePrimes_of_PNT pnt
