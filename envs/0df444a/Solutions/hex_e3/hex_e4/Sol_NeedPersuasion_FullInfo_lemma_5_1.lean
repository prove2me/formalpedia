-- Prove2me | solution 1 for NeedPersuasion.FullInfo.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-12T15:59:07.503843+00:00
-- url     : https://prove2.me/submissions/2f9ae7b8-0446-46d6-816a-5bc65b07138b

import Mathlib
import Definitions.hex_e1.hex_1d.Def_NeedPersuasion_FullInfo_Model
import Theorems.hex_ac.hex_62.Thm_NeedPersuasion_FirstBest_lemma_5_1

open NeedPersuasion.FullInfo

theorem solution (M : Model) (hM : M.Standing) (hH : 0 < M.lamH)
    (hFin : Summable (fun n : ℕ => M.lamH ^ n * M.uH n)) :
    StrictAntiOn (WHx M) (Set.Ici 0) := by
  let M' : NeedPersuasion.FirstBest.Model :=
    { lamL := M.lamL, lamH := M.lamH, uL := M.uL, uH := M.uH }
  have hM' : M'.Standing := hM
  have hH' : 0 < M'.lamH := hH
  have hFin' : Summable (fun n : ℕ => M'.lamH ^ n * M'.uH n) := hFin
  have h := NeedPersuasion.FirstBest.lemma_5_1 M' hM' hH' hFin'
  have hfun : (fun x => NeedPersuasion.FullInfo.WHx M x) =
      (fun x => NeedPersuasion.FirstBest.WHx M' x) := by
    funext x
    rfl
  rw [show NeedPersuasion.FullInfo.WHx M = fun x => NeedPersuasion.FullInfo.WHx M x from rfl, hfun]
  exact h
