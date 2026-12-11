-- Prove2me | solution 1 for QuantumWassersteinQEC.code_422_stabilizer_commutativity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:48:55.350759+00:00
-- url     : https://prove2.me/submissions/f2914654-92f8-4d3a-9065-ee188af04615

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution :
    sympInner 4 15 0 0 15 = 0 ∧
    (List.range 16).all (fun x =>
      (List.range 16).all (fun z =>
        if pauliWeight 4 x z == 1 then
          (sympInner 4 x z 15 0 == 1) || (sympInner 4 x z 0 15 == 1)
        else true)) = true := by
  decide
