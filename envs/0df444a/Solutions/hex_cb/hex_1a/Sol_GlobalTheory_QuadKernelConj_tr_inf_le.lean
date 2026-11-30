-- Prove2me | solution 1 for GlobalTheory.QuadKernelConj.tr_inf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:01:31.803569+00:00
-- url     : https://prove2.me/submissions/30605756-a1ea-4edc-a68d-ea23ee5f0797

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a8.hex_ea.Def_GroundTheory_GlobalFields_Artin_LogCharpoly
import Definitions.hex_90.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjOnInterQuadraticKernelsOfTraceEq
import Theorems.hex_d5.hex_09.Thm_GlobalTheory_QuadKernelConj_tr_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
open GlobalTheory GlobalTheory.QuadKernelConj
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
namespace GlobalTheory.QuadKernelConj
theorem _root_.solution (ρ : Γ →* GL (Fin n) k) (g : Γ) (U V : Submodule k (Fin n → k)) :
    tr ρ g (U ⊓ V) ≤ tr ρ g U ⊓ tr ρ g V :=
  le_inf (tr_mono ρ g inf_le_left) (tr_mono ρ g inf_le_right)
end GlobalTheory.QuadKernelConj
