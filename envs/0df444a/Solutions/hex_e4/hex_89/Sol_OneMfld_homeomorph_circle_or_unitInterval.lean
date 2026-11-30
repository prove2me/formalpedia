-- Prove2me | solution 1 for OneMfld.homeomorph_circle_or_unitInterval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:51:30.574043+00:00
-- url     : https://prove2.me/submissions/58e07b75-9062-428f-8847-c4a82e907f34

import Definitions.hex_1e.hex_61.Def_OneMfld_Classification
import Definitions.hex_f3.hex_d4.Def_OneMfld_Solution

set_option autoImplicit true

namespace OneMfld
theorem _root_.solution
    (M : Type*) [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    [T2Space M] [ChartedSpace NNReal M] :
    Nonempty (M ≃ₜ Circle) ∨ Nonempty (M ≃ₜ {x : ℝ // 0 ≤ x ∧ x ≤ 1}) := by
  rcases classification (M := M) ‹ChartedSpace NNReal M› with e | e
  · exact Or.inl ⟨e⟩
  · exact Or.inr ⟨e⟩
end OneMfld
