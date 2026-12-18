-- Prove2me | solution 1 for DaycareSiblings.trip_chain_min
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:14:10.520267+00:00
-- url     : https://prove2.me/submissions/6d13c665-ba53-4ae7-8a35-a6af91f2460a

import Mathlib
import Definitions.hex_df.hex_8c.Def_DaycareSiblings_UtilityModel

open DaycareSiblings

theorem solution {D : Type*} [DecidableEq D] (homeDist : D → ℝ) (facDist : D → D → ℝ)
    (parental : D)
    (hhome : ∀ d, 0 ≤ homeDist d) (hfac : ∀ d d', 0 ≤ facDist d d')
    (hself : ∀ d, facDist d d = 0)
    (htri : ∀ d d', homeDist d ≤ homeDist d' + facDist d' d)
    (d d' : D) :
    tripChain homeDist facDist parental d d ≤ tripChain homeDist facDist parental d d' := by
  unfold tripChain
  by_cases hd : d = parental
  · simp only [hd, if_true]
    split_ifs
    · exact le_rfl
    · exact hhome d'
  · simp only [hd, if_false, hself, add_zero, min_self]
    split_ifs
    · exact le_rfl
    · exact le_min (by linarith [hfac d d']) (htri d d')
