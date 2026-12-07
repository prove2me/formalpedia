-- Prove2me | solution 1 for NonlinearChoiAndo.pauli4_tr_x2_exact_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:20:27.277252+00:00
-- url     : https://prove2.me/submissions/9e6a844e-5072-4f3d-b489-45c923315c67

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution :
    (pauliPairTr pI pI = 2 ∧ pauliPairTr pI pJ = 0 ∧
     pauliPairTr pI pZ = 0 ∧ pauliPairTr pI pX = 0 ∧
     pauliPairTr pJ pZ = 0 ∧ pauliPairTr pJ pX = 0 ∧
     pauliPairTr pZ pX = 0) ∧
    (pauliPairTrSq pI pI + pauliPairTrSq pI pJ - pauliPairTrSq pI pZ - pauliPairTrSq pI pX = -4) ∧
    (pauliPairTrSq pJ pI + pauliPairTrSq pJ pJ - pauliPairTrSq pJ pZ - pauliPairTrSq pJ pX = -4) ∧
    (pauliPairTrSq pZ pI + pauliPairTrSq pZ pJ - pauliPairTrSq pZ pZ - pauliPairTrSq pZ pX = 4) ∧
    (pauliPairTrSq pX pI + pauliPairTrSq pX pJ - pauliPairTrSq pX pZ - pauliPairTrSq pX pX = 4) := by
  decide
