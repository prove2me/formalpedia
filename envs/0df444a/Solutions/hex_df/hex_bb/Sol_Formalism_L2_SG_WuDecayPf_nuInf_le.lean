-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.nuInf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:34:21.111915+00:00
-- url     : https://prove2.me/submissions/5c2e26d5-beaa-4ee1-9518-c1a70b9505db

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_73.hex_e9.Thm_P2M_Formalism_L2_SG_WuDecayPf_normInf_nonneg__19724dd81ef0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution (u : D.what₂.Word) (x s : X.B.I.Ginf) (hs : s ∈ X.SinfU u) :
    nuInf X u x ≤ normInf X (s * x) := by
  unfold nuInf
  have hb : BddBelow (Set.range fun t : X.SinfU u => normInf X ((t : X.B.I.Ginf) * x)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact normInf_nonneg' X _⟩
  exact ciInf_le hb (⟨s, hs⟩ : X.SinfU u)
end Formalism.L2.SG.WuDecayPf
