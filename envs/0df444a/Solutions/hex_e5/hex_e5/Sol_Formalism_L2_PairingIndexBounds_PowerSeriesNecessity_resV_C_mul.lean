-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.resV_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:52:26.504595+00:00
-- url     : https://prove2.me/submissions/ac1f94d0-d81c-4782-9aa5-3b0a56bebf7f

import Definitions.hex_b9.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_RepRed
import Definitions.hex_6c.hex_89.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_AdmRed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
theorem _root_.solution {ι κ R : Type} [CommSemiring R] (f : κ → ι) (c : R) (Th : MvPowerSeries ι R) :
    resV f (MvPowerSeries.C c * Th) = MvPowerSeries.C c * resV f Th := by
  ext n
  show MvPowerSeries.coeff (Finsupp.mapDomain f n) (MvPowerSeries.C c * Th) =
    MvPowerSeries.coeff n (MvPowerSeries.C c * resV f Th)
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul]
  all_goals rfl
end Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
