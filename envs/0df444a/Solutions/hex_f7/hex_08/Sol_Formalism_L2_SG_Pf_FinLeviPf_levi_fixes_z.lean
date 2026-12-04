-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinLeviPf.levi_fixes_z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:38.782212+00:00
-- url     : https://prove2.me/submissions/ed8b895f-9e5b-4767-80be-a610b615ffbd

import Mathlib
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_b3.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_FinLevi
import Theorems.hex_fa.hex_ea.Thm_Formalism_L2_SG_Pf_FinLeviPf_levi_projection_z_zero
import Theorems.hex_66.hex_a1.Thm_Formalism_L2_SG_Pf_FinLeviPf_Hm_fix
import Theorems.hex_19.hex_81.Thm_Formalism_L2_SG_Pf_Level_Hm_fix
import Theorems.hex_6e.hex_e9.Thm_Formalism_L2_SG_Pf_Level_levi_projection_z_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open scoped TensorProduct
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinLeviPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word}
variable {G G' : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)}
namespace Formalism.L2.SG.Pf.FinLeviPf
theorem _root_.solution : Hm X u G *ᵥ zA X u = zA X u := by
  exact Hm_fix _ (levi_projection_z_zero X u)
end Formalism.L2.SG.Pf.FinLeviPf
