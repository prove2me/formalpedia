-- Prove2me | solution 1 for Formalism.L2.SG.Pf.conjL_forall_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:14.215954+00:00
-- url     : https://prove2.me/submissions/1a0751d1-8ef8-4d20-85e9-a240a2d66cf4

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_e2.hex_21.Thm_Formalism_L2_SG_Pf_conjL_apply
import Theorems.hex_2f.hex_b6.Thm_Formalism_L2_SG_Pf_mem_map_apply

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
namespace Formalism.L2.SG.Pf
theorem _root_.solution (Y : S.V →ₗ[E] S.V) (U W : Submodule E S.V) :
    (∀ x ∈ U.map (β : S.V →ₗ[E] S.V), conjL β Y x ∈ W.map (β : S.V →ₗ[E] S.V)) ↔
      ∀ y ∈ U, Y y ∈ W := by
  constructor
  · intro h y hy
    have := h (β y) (Submodule.mem_map_of_mem hy)
    rwa [conjL_apply, mem_map_apply] at this
  · intro h x hx
    rw [Submodule.mem_map_equiv] at hx
    have := h _ hx
    rw [← mem_map_apply β, ← conjL_apply, LinearEquiv.apply_symm_apply] at this
    exact this
end Formalism.L2.SG.Pf
