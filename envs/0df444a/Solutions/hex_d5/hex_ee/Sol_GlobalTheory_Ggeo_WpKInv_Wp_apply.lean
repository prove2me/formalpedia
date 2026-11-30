-- Prove2me | solution 1 for GlobalTheory.Ggeo.WpKInv.Wp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:11:41.884046+00:00
-- url     : https://prove2.me/submissions/5fa594df-34e9-42bd-8225-d4af575e2db7

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_e6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0WeightPartNoInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Ggeo GlobalTheory.Ggeo.WpKInv
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
namespace GlobalTheory.Ggeo.WpKInv
theorem _root_.solution (i : N.Loc) (ρ : G H.E N.Om →* GL (Fin R.r) (N.O i)) (g : G H.E N.Om)
    (v : Fin R.r → N.O i) :
    Glob.Wp N i ρ g v = ((((N.chi i 1 g)⁻¹ : (N.O i)ˣ) : N.O i) •
      ((ρ g : GL (Fin R.r) (N.O i)) : Matrix (Fin R.r) (Fin R.r) (N.O i))).mulVec v := by
  rw [Matrix.smul_mulVec]
  rfl
end GlobalTheory.Ggeo.WpKInv
