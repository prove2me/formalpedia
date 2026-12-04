-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinLeviPf.Hm_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:37:31.382748+00:00
-- url     : https://prove2.me/submissions/fc8fdef9-e615-4100-98f6-86f21d3a3f81

import Mathlib
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_b3.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_FinLevi
import Theorems.hex_66.hex_a1.Thm_Formalism_L2_SG_Pf_FinLeviPf_Hm_fix
import Theorems.hex_19.hex_81.Thm_Formalism_L2_SG_Pf_Level_Hm_fix
import Theorems.hex_e7.hex_3e.Thm_Formalism_L2_SG_Pf_Level_PW_e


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
theorem _root_.solution (a : Fin D.R.rS) : Hm X u G *ᵥ eA X a = eA X a := by
  exact Hm_fix _ (PW_e X u a)
end Formalism.L2.SG.Pf.FinLeviPf
