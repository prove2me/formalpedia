-- Prove2me | solution 1 for Formalism.L2.SG.Pf.perpS_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:52:03.189139+00:00
-- url     : https://prove2.me/submissions/e127e008-b878-4c92-a8b1-4d4056d1aac9

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_9f.hex_b6.Thm_Formalism_L2_SG_Pf_mem_orth_iff_sat
import Theorems.hex_82.hex_72.Thm_Formalism_L2_SG_Pf_orth_map_sat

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) {T T' : E}
include hβ
namespace Formalism.L2.SG.Pf
theorem _root_.solution (U : Submodule E S.V) :
    perpS S (U.map (β : S.V →ₗ[E] S.V)) = (perpS S U).map (β : S.V →ₗ[E] S.V) := by
  have h1 : ∀ U' : Submodule E S.V, perpS S U' = orth S U' := by
    intro U'
    ext v
    rw [mem_orth_iff_sat β hβ]
    rfl
  rw [h1, h1, orth_map_sat β hβ]
end Formalism.L2.SG.Pf
