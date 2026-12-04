-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinLeviPf.finLeviC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:23:38.640357+00:00
-- url     : https://prove2.me/submissions/2a648b82-37dd-4e24-b9df-252900f0c664

import Mathlib
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_b3.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_FinLevi
import Theorems.hex_59.hex_a9.Thm_Formalism_L2_SG_Pf_FinLeviPf_finLevi_holds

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
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.FinLeviPf
theorem _root_.solution : Formalism.L2.SG.Pf.FinLeviC := by
  intro D X u
  exact finLevi_holds X u
end Formalism.L2.SG.Pf.FinLeviPf
