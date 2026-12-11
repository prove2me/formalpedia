-- Prove2me | solution 1 for Conway99Terwilliger.involution_q0_srg_obstructions
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:22:43.47307+00:00
-- url     : https://prove2.me/submissions/bb7d7fad-ba09-4854-ad01-980e670164bd

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    (List.range 10).all (fun x => x * x ≠ 17 ∧ x * x ≠ 33 ∧ x * x ≠ 41) = true ∧
    (88 : Nat) % 5 ≠ 0 := by decide
