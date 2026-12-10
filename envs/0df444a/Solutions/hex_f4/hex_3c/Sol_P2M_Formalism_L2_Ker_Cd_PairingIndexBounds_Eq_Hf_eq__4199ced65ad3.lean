-- Prove2me | solution 1 for P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Hf_eq__4199ced65ad3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T12:18:35.979827+00:00
-- url     : https://prove2.me/submissions/b02ceb73-5316-46be-8d9a-e77b6f386220

import Definitions.hex_4b.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_GMConjTranspose
import Definitions.hex_0c.hex_20.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemSmulLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : Car}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
theorem _root_.solution (T : TaylorLogMetric.Tor D) {N N' : ℕ} (z w : TaylorLogMetric.VC D N N') :
    TaylorLogMetric.Hf D T z w = Ker.formV (TaylorLogMetric.area T.abelian₂) D.what₂.Tau N N' z w := rfl
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
