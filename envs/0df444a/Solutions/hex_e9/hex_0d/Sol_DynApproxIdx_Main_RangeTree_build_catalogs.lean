-- Prove2me | solution 1 for DynApproxIdx.Main.RangeTree.build_catalogs
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:49:25.858183+00:00
-- url     : https://prove2.me/submissions/bff7b2b2-6214-494a-bba7-378c80f8df31
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram
import Theorems.hex_27.hex_a5.Thm_DynApproxIdx_Main_RangeTree_RAM_compiled_fragments
import Theorems.hex_60.hex_fc.Thm_DynApproxIdx_Main_RangeTree_RAM_build_bounded_trace


open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM

theorem solution :
    ∃ (build : Program) (B : ℝ) (u : ℕ), 0 ≤ B ∧
    ∀ (erase query : Program) (pts : Points) (σ w : ℕ),
      BoundedWords (pointWords pts) σ → u * Nat.clog 2 (σ + 3) ≤ w →
      ∀ ω : ℕ → BitVec w,
        let P := link build erase query
        let start := initConfig w (pointWords pts)
        LeReal (time P ω start) (B * ((pts.length : ℝ) + 1) * L pts) ∧
        ∃ st, complete P ω start = some st ∧ Ready build.length st pts {i | i < pts.length} := by
  exact ⟨buildProgram, compiled_fragments.1 build_bounded_trace⟩
