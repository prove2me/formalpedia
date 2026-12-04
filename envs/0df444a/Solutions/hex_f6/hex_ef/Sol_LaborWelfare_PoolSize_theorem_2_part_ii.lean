-- Prove2me | solution 1 for LaborWelfare.PoolSize.theorem_2_part_ii
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:38:31.513736+00:00
-- url     : https://prove2.me/submissions/a3c2b17d-cb61-4d2d-9b03-0fae97c30622

import Mathlib
import Definitions.hex_5e.hex_45.Def_LaborWelfare_PoolSize_Setting
import Theorems.hex_07.hex_91.Thm_LaborWelfare_PoolSize_theorem_2
namespace LaborWelfare.PoolSize

open MeasureTheory Filter Topology

/-- Proof of Theorem 2, Part (ii), pp. OA6–OA7: for `h > 0` the utilization `ρ* = D*/S*` increases in
`N` on `(N̲, N̂^ρ_0)` and decreases on `(N̂^ρ_0, ∞)`, for some `N̂^ρ_0 > N̲`, `N̂^ρ_0 > 0`. -/
theorem _root_.solution (M : Model) (hM : M.Std) (hh : 0 < M.h) (opt : ℝ → Outcome) (hopt : ∀ N, Nlow M < N → IsOptimal M N (opt N)) :
    ∃ N₀, 0 < N₀ ∧ Nlow M < N₀ ∧
      StrictMonoOn (fun N => util (opt N)) (Set.Ioo (Nlow M) N₀) ∧
      StrictAntiOn (fun N => util (opt N)) (Set.Ioi N₀) := by
  first
  | exact (((((LaborWelfare.PoolSize.theorem_2 M hM opt (fun N => (fun hh1 => ((hopt N) hh1))))).2 hh)).2).1
  | (intros; exact (((((LaborWelfare.PoolSize.theorem_2 M hM opt (fun N => (fun hh1 => ((hopt N) hh1))))).2 hh)).2).1)
  | (apply LaborWelfare.PoolSize.theorem_2 <;> first | assumption | infer_instance)

end LaborWelfare.PoolSize
