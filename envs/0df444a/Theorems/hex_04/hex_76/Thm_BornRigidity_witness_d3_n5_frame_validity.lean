-- Prove2me | Theorems.hex_04.hex_76.Thm_BornRigidity_witness_d3_n5_frame_validity
-- name    : BornRigidity.witness_d3_n5_frame_validity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:32:23.875192+00:00
-- url     : https://prove2.me/theorems/04765850-5915-5525-8a23-f0e052409634
-- title:
--   Witness d3 n5 frame validity (ARR-2026-0DZQ2WNKPW8GCTPA)
-- statement:
--   Formalized theorem `BornRigidity.witness_d3_n5_frame_validity` from **Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above** (`ARR-2026-0DZQ2WNKPW8GCTPA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L410-L416

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.witness_d3_n5_frame_validity :
    witnessVecs.all (fun v => dot3 v v == 14) = true ∧
    witnessVecs.foldl (fun acc v => (acc.1 + v.1, acc.2.1 + v.2.1, acc.2.2 + v.2.2)) (0, 0, 0) == (0, 0, 0) ∧
    witnessPairDots.all (fun u => decide (u < 14)) = true ∧
    witnessPairDots.foldl (· + ·) 0 == -35 ∧
    witnessCTail == qNorm 666931953 75361000 := by sorry
