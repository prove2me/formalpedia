-- Prove2me | solution 1 for Formalism.MainNotions.KernelEntryData.geV_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:01:38.283774+00:00
-- url     : https://prove2.me/submissions/bd962f12-d94a-438d-99bb-d6cd3f076a21

import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_3c.hex_ab.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_KernelEntryData
import Definitions.hex_6e.hex_cb.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementFormalValuationAllFields

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable (p : ℕ) {Kc : Type} [Field Kc] (Oc : Subring Kc)
namespace Formalism.MainNotions.KernelEntryData
theorem _root_.solution {c x : Kc} {g : ℝ} (hc : c ∈ Oc) (h : geV p Oc x g) : geV p Oc (c * x) g := by
  intro a b hb hab
  rw [mul_pow, mul_assoc]
  exact Oc.mul_mem (Oc.pow_mem hc b) (h a b hb hab)
end Formalism.MainNotions.KernelEntryData
