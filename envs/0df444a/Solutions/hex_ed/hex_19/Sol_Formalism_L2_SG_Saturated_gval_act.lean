-- Prove2me | solution 1 for Formalism.L2.SG.Saturated.gval_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:18:46.085912+00:00
-- url     : https://prove2.me/submissions/0b6b660d-b744-4923-8085-62fe303556b9

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Theorems.hex_15.hex_4b.Thm_Formalism_L2_SG_Saturated_gval_mapL
import Theorems.hex_54.hex_2c.Thm_Formalism_L2_SG_Saturated_mapL_eq_self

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}
namespace Formalism.L2.SG.Saturated
theorem _root_.solution (β : AutF Λ F) (F' : LFlag S r T') : Gval F (act β F') = Gval F F' := by
  have h := gval_mapL β.1 (AutF.isom β) F F'
  rw [mapL_eq_self β.1 (AutF.isom β) F (mem_AutF.mp β.2).2.1 (mem_AutF.mp β.2).2.2] at h
  exact h
end Formalism.L2.SG.Saturated
