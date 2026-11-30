-- Prove2me | solution 1 for TunnellMap.frame_span_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:05:57.660546+00:00
-- url     : https://prove2.me/submissions/66f31e45-7aab-410a-8631-44e97cf86b6b

import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Theorems.hex_f2.hex_84.Thm_TunnellMap_linComb3_zero
import Theorems.hex_84.hex_91.Thm_TunnellMap_OrthogonalFrame_affine_coset


set_option autoImplicit true
open TunnellMap
variable {p : Triple} (F : OrthogonalFrame p)
namespace TunnellMap
theorem _root_.solution {r : Triple} (hr : dot p r = 0) :
    ∃! ab : ℤ × ℤ, r = span2 ab.1 ab.2 F.e₁ F.e₂ := by
  obtain ⟨ab, hab, huniq⟩ := F.affine_coset 0 r hr
  refine ⟨ab, by rw [hab, linComb3_zero], ?_⟩
  intro cd hcd
  refine huniq cd ?_
  show r = linComb3 cd.1 cd.2 0 F.e₁ F.e₂ F.z
  rw [linComb3_zero]; exact hcd
end TunnellMap
