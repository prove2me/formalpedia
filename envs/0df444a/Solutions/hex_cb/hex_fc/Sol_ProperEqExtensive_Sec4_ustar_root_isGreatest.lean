-- Prove2me | solution 1 for ProperEqExtensive.Sec4.ustar_root_isGreatest
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:19:16.753489+00:00
-- url     : https://prove2.me/submissions/8e9d81ea-6f49-406c-a344-aabf18555d6f

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_0d.hex_c7.Thm_ProperEqExtensive_Sec4_ustar_attained

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem ustar_root_isGreatest' (T : TFDP) (u : Fin T.m → ℝ) :
    IsGreatest ((fun x => ip u x) '' T.seqPoly) (T.ustar u T.root) := by
  obtain ⟨x, hx, -, hval, hmax⟩ := ustar_attained T u T.root
  refine ⟨⟨x, hx, hval⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [← hval]
  exact hmax y hy hy.1

end ProperEqExtensive.Sec4

open ProperEqExtensive in
theorem solution (T : TFDP) (u : Fin T.m → ℝ) :
    IsGreatest ((fun x => ip u x) '' T.seqPoly) (T.ustar u T.root) :=
  ProperEqExtensive.Sec4.ustar_root_isGreatest' T u
