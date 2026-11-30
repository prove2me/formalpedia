-- Prove2me | solution 1 for GlobalTheory.LocM.Loc.pi_fjN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:24:12.407038+00:00
-- url     : https://prove2.me/submissions/97067dd0-e19b-41e8-a008-8a70a4225c24

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable (L : ι → ModuliIntegralCharts.Loc D r j p)
namespace GlobalTheory.LocM
namespace Loc
theorem _root_.solution (l : ModuliIntegralCharts.PsiT D → ℕ → ℤ) (f : (Loc.pi L).Sec ((Loc.pi L).Lb l)) (v : ι)
    (t : (L v).FJd) (χ : (L v).Chr t) :
    (Loc.pi L).fjN l f ⟨v, t⟩ χ = (L v).fjN l (f v) t χ := rfl
end Loc
end GlobalTheory.LocM
