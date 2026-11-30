-- Prove2me | solution 1 for Formalism.ExponentWindows.G.reduction_degree_module
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:59:56.810993+00:00
-- url     : https://prove2.me/submissions/20b034c9-1e4a-4719-a715-a3cffcf2c8c1

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_6b.hex_a6.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_tp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G
theorem _root_.solution : RDmod := by
  intro hR LL Ks D _ _ _ _ _ Fil kind G S η g b hF hG hS hη hGg hSg hηg hgb hJ
  have key : ∀ i, NbK kind b (UOf kind b η Fil) (i - g) ≤ Fil (-i) ∧
      Fil (-i) ≤ NbK kind b (UOf kind b η Fil) (i + g) := by
    cases kind with
    | thin => exact (hR LL D Fil G S η g (g + 1) hF hG hS hη hGg hSg hηg (by omega)).1 hJ
    | up =>
      exact (hR LL D Fil G S η g b hF hG hS hη hGg hSg hηg (hgb (by intro h; cases h))).2.1 hJ
    | down =>
      exact (hR LL D Fil G S η g b hF hG hS hη hGg hSg hηg (hgb (by intro h; cases h))).2.2 hJ
  constructor
  · intro f hf i
    rw [cf_tp]
    exact Submodule.baseChange_mono Ks (key i).1 (hf (i - g))
  · intro f hf i
    rw [cf_tp]
    have := (key (i - g)).2
    rw [sub_add_cancel] at this
    exact Submodule.baseChange_mono Ks this (hf (i - g))
end Formalism.ExponentWindows.G
