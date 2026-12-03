-- Prove2me | solution 1 for Formalism.L2.G.Model.isIrrHW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:58:01.561981+00:00
-- url     : https://prove2.me/submissions/7fdaa229-f3ed-4ce5-a1bb-1c227ce28517

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Theorems.hex_97.hex_4b.Thm_Formalism_L2_G_Model_isGLRep
import Theorems.hex_09.hex_3a.Thm_Formalism_L2_G_Model_isHWV
import Theorems.hex_f6.hex_54.Thm_Formalism_L2_G_Model_gen_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] (k : ℕ) (ν : Fin k → ℕ)
variable {K k ν}
variable (K k ν)
variable {K k ν}
namespace Formalism.L2.G.Model
theorem _root_.solution [CharZero K] (hν : Antitone ν) :
    IsIrrHW (EV K k ν) (fun a => (ν a : ℤ)) (hwV K k ν hν) :=
  ⟨isGLRep, fun a b hab => by
    show ((ν b : ℕ) : ℤ) ≤ ((ν a : ℕ) : ℤ)
    exact_mod_cast hν hab, isHWV hν, gen_top hν⟩
end Formalism.L2.G.Model
