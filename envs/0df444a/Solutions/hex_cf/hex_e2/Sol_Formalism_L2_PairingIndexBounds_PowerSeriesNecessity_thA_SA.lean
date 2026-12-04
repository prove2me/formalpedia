-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.thA_SA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:43:08.442454+00:00
-- url     : https://prove2.me/submissions/6b2920fd-b0ea-46ff-baab-70fa3ed0c4d3

import Definitions.hex_0e.hex_28.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_AdmTwoPendantIff
import Definitions.hex_69.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_SubstInvFActS
import Theorems.hex_6a.hex_72.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_subst_invF_actS
import Theorems.hex_95.hex_1e.Thm_Formalism_L2_G_Pend_hasSubst_actS
import Theorems.hex_4c.hex_e3.Thm_Formalism_L2_G_Pend_hasSubst_invF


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
open scoped Kronecker Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
theorem _root_.solution (X : Sys p) (Kc : Type) [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ}
    {La : X.Lt j} {La' : X.Lt (j + 1)} {L0 : (X.Pj j).Tup} (γ : (X.Lv.lev j La.1).Γ)
    (h : La.2 = (X.Lv.lev j La.1).smul γ L0) (φ : Frm X j La La') (f : MvPowerSeries (X.ZA j) Kc) :
    thA Kc φ (SA X Kc j (gamAt X j La.1 γ) f) = thA Kc (frmMove X γ h φ) f := by
  have hI : MvPowerSeries.HasSubst (invF Kc φ) := by apply hasSubst_invF
  have hA : MvPowerSeries.HasSubst (actS X Kc j (gamAt X j La.1 γ)) := by apply hasSubst_actS
  unfold thA SA
  rw [MvPowerSeries.subst_comp_subst_apply hA hI]
  congr 1
  funext z
  exact subst_invF_actS X Kc γ h φ z
end Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
