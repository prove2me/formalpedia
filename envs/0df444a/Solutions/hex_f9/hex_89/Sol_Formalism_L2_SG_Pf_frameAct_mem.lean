-- Prove2me | solution 1 for Formalism.L2.SG.Pf.frameAct_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:22:48.875051+00:00
-- url     : https://prove2.me/submissions/844d07d1-584f-40c1-b540-c0d610ae86c0

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_5d.hex_c8.Thm_Formalism_L2_SG_Pf_smul_O

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {P : Ideal (𝓞 E)} [P.IsPrime] {M : Submodule (𝓞 E) S.V} {f : Fin (r + 1) → S.V}
    (hf : ∀ a, f a ∈ Formalism.HermitianLatticesTheory.localization₂ P M) (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)) (b : Fin (r + 1)) :
    frameAct f ξ b ∈ Formalism.HermitianLatticesTheory.localization₂ P M := by
  unfold frameAct
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [← smul_O]
  exact Submodule.smul_mem _ _ (hf a)
end Formalism.L2.SG.Pf
