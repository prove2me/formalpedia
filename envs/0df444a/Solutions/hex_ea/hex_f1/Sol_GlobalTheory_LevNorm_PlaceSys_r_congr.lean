-- Prove2me | solution 1 for GlobalTheory.LevNorm.PlaceSys.r_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:40:23.928384+00:00
-- url     : https://prove2.me/submissions/7117e9c3-c17c-4ed3-8fb7-ce26cae92e0e

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Theorems.hex_a7.hex_57.Thm_GlobalTheory_LevNorm_PlaceSys_exists_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV
open GlobalTheory GlobalTheory.LevNorm
attribute [instance] PlaceSys.fK
open GlobalTheory.LevNorm.PlaceSys
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q}
  (Z : PlaceSys A S P k r)
namespace GlobalTheory.LevNorm.PlaceSys
theorem _root_.solution (Q : P) {s t : S} (h : Z.p Q s = Z.p Q t) : r Q s = r Q t := by
  obtain ⟨ρ, -, hρ⟩ := Z.exists_res Q
  rw [← hρ, ← hρ, show Z.pO Q s = Z.pO Q t from Subtype.ext h]
end GlobalTheory.LevNorm.PlaceSys
