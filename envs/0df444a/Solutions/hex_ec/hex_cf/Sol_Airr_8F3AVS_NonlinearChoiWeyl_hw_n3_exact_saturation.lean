-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.hw_n3_exact_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:42:07.411077+00:00
-- url     : https://prove2.me/submissions/df3879bf-cf96-4a4d-941e-40ce5fc0a0cd

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution :
    (List.finRange 3).all (fun a =>
      (List.finRange 3).all (fun b => decide (det3E (hw3 a b) = EInt.one))) = true ∧
    (List.finRange 3).all (fun a1 =>
      (List.finRange 3).all (fun b1 =>
        (List.finRange 3).all (fun a2 =>
          (List.finRange 3).all (fun b2 =>
            let tr := hsInner3E (hw3 a1 b1) (hw3 a2 b2)
            decide (tr.normSq = if a1 = a2 && b1 = b2 then 9 else 0))))) = true := by decide
