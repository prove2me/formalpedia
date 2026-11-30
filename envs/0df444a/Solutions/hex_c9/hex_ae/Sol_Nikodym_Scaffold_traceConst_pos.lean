-- Prove2me | solution 1 for Nikodym.Scaffold.traceConst_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:23:03.443099+00:00
-- url     : https://prove2.me/submissions/1e7735bd-e2d7-4969-9785-991c04dae640

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Theorems.hex_33.hex_c6.Thm_Nikodym_Scaffold_gamma_pos

set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
namespace Nikodym.Scaffold
theorem _root_.solution {n : ℕ} {K₀ : ℝ} (hK₀ : 0 < K₀) (hn : 1 ≤ n) : 0 < traceConst n K₀ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  have := gamma_pos
  unfold traceConst
  positivity
end Nikodym.Scaffold
