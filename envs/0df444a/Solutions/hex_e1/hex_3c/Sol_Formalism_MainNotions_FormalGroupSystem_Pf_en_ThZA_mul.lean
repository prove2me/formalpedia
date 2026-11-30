-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.en_ThZA_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:52:42.959473+00:00
-- url     : https://prove2.me/submissions/9d9cf9b1-ae2b-4166-8d87-6d419f505d49

import Definitions.hex_7f.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FacEmbDomain
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Theorems.hex_d7.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_coordZA_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (K' : Type) [Field K'] [Algebra (K0 p) K'] (j : ℕ) (f g : MvPowerSeries (X.EA j ⊕ X.EA j) K') :
    X.ThZA K' j (f * g) = X.ThZA K' j f * X.ThZA K' j g :=
  MvPowerSeries.subst_mul (en_coordZA_hs X K' j) f g
end Formalism.MainNotions.FormalGroupSystem.Pf
