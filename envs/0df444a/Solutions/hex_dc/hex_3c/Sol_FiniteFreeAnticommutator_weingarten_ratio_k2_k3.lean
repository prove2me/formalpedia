-- Prove2me | solution 1 for FiniteFreeAnticommutator.weingarten_ratio_k2_k3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:37:56.072771+00:00
-- url     : https://prove2.me/submissions/bb01f570-ad0a-4c1c-a6a9-379eec534416

theorem solution (d : Int) :
    (d + 2) * (d * (d - 1) * (d + 1)) = (d + 1) * (d * (d - 1) * (d + 2)) ∧
    (d + 2) * (d * (d - 2) * (d - 1) * (d + 1)) = (d + 1) * (d * (d - 2) * (d - 1) * (d + 2)) := by
  grind
