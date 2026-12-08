-- Prove2me | solution 2 for Formalism.MainNotions.ColumnSystems.Pf.mem_Pol_iffW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:07:07.259939+00:00
-- url     : https://prove2.me/submissions/f10a404c-0d67-4bc6-8456-64daba994c16

import Definitions.hex_3e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCoreDef
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_7c.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {X : Loc} {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {d : X.TT × Bool → ℕ} {P : RHH O X} :
    P ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) d ↔ ∀ l, HomW (mdHom X l) (d l) P := by
  unfold Pol
  rw [mem_restrictSupport_iff]
  constructor
  · intro h l m hm
    exact h (Finset.mem_coe.2 hm) l
  · intro h m hm l
    exact h l m (Finset.mem_coe.1 hm)
end Formalism.MainNotions.ColumnSystems.Pf
