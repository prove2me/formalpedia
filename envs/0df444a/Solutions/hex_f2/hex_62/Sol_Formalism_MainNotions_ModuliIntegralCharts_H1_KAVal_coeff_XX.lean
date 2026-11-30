-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal.coeff_XX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:27:40.454164+00:00
-- url     : https://prove2.me/submissions/3aa346c6-84ad-472f-bdfe-e875897074a8

import Definitions.hex_e2.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndExp
import Definitions.hex_03.hex_45.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConstantCoeffPolyAdd
import Definitions.hex_9e.hex_0d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PartialDerivativeExponent
import Definitions.hex_a9.hex_7c.Def_ReciprocityTheory_ReductiveGroups_Models_FiniteGeneration_FiniteGenerationProofs_SolveV
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_KillAddFin
import Definitions.hex_29.hex_02.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_KillAddVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal
variable {S : Type} [CommRing S] {N : ℕ}
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal
theorem _root_.solution (e : Fin 1 × Fin N →₀ ℕ) (s t : Fin 1 × Fin N) :
    coeff e (X s * X t : MvPowerSeries (Fin 1 × Fin N) S) =
      if e = Finsupp.single s 1 + Finsupp.single t 1 then 1 else 0 := by
  rw [X, X, monomial_mul_monomial, mul_one, coeff_monomial]
end Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal
