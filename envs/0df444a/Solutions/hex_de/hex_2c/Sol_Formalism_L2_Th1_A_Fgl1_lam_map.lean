-- Prove2me | solution 1 for Formalism.L2.Th1.A.Fgl1.lam_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T10:45:27.042027+00:00
-- url     : https://prove2.me/submissions/140f63d9-bcb0-402a-950f-b54b30abf2d8

import Definitions.hex_31.hex_7c.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementG
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_f4.hex_2f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FormalGroupEqWSeries
import Theorems.hex_0a.hex_9b.Thm_Formalism_L2_Th1_A_Fgl1_wSer_map
import Theorems.hex_26.hex_db.Thm_Formalism_L2_Th1_A_Fgl1_coeff_lam
import Theorems.hex_a4.hex_dc.Thm_Formalism_ELL_WeierstrassChordSeries_coeff_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.Fgl1
local notation "L" i => MvPowerSeries.coeff (Finsupp.single i 1)
local notation "cc" => MvPowerSeries.constantCoeff
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (W : WeierstrassCurve R) (φ : R →+* S)
namespace Formalism.L2.Th1.A.Fgl1
theorem _root_.solution : MvPowerSeries.map φ (lam W) = lam (W.map φ) := by
  ext e
  rw [MvPowerSeries.coeff_map, coeff_lam, coeff_lam, ← wSer_map, PowerSeries.coeff_map]
end Formalism.L2.Th1.A.Fgl1
