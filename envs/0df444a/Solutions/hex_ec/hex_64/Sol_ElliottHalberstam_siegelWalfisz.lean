-- Prove2me | solution 1 for ElliottHalberstam.siegelWalfisz
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:32:43.750906+00:00
-- url     : https://prove2.me/submissions/ce6acdb0-bff8-445a-9eb1-6ea43d975d9e

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem
import Theorems.hex_b6.hex_74.Thm_ElliottHalberstam_siegelWalfisz_of_char
import Theorems.hex_76.hex_20.Thm_ElliottHalberstam_siegelWalfiszChar_of_siegel
import Theorems.hex_eb.hex_fa.Thm_ElliottHalberstam_siegel

section
open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- **Siegel's theorem implies the Siegel–Walfisz theorem.** -/
theorem siegelWalfisz_of_siegel (hS : SiegelStatement) : SiegelWalfiszStatement :=
  siegelWalfisz_of_char (siegelWalfiszChar_of_siegel hS)

end ElliottHalberstam
end

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
theorem solution : SiegelWalfiszStatement := siegelWalfisz_of_siegel siegel
