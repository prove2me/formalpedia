-- Prove2me | solution 1 for DynamicDiameterCore.sumFin_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:38:13.044895+00:00
-- url     : https://prove2.me/submissions/551bc379-4eff-44d0-b453-5930d2117d38

import Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E

open DynamicDiameterCore

theorem solution {d : Nat} (f g : Fin d → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction d with
  | zero => unfold sumFin; omega
  | succ d ih => unfold sumFin; dsimp only; rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; omega
