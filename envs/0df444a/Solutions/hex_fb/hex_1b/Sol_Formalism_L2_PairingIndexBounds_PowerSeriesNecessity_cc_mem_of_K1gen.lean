-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.cc_mem_of_K1gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:15.318446+00:00
-- url     : https://prove2.me/submissions/32f07466-ae77-48a5-8735-14497c1096a1

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_ca.hex_7a.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_CcMemOfK1loc
import Theorems.hex_af.hex_eb.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_cc_expS
import Theorems.hex_3c.hex_d1.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_cc_inParamK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
theorem _root_.solution {ι : Type} [Fintype ι] {K1 : Type} [Field K1] [Algebra (K0 p) K1] {R1 : Subring K1}
    {be : MvPowerSeries (Fin 2) (K0 p)} {Th : MvPowerSeries (ι ⊕ ι) K1} (h : ExtensionGeneratorCondition p K1 R1 be Th) :
    MvPowerSeries.constantCoeff Th ∈ R1 := by
  obtain ⟨Ph, U, hTh, hU, -⟩ := h
  have hU0 := hU 0
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, cc_inParamK] at hU0
  rw [hTh, map_mul, MvPowerSeries.constantCoeff_map, cc_expS, map_one, one_mul]
  exact hU0
end Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
