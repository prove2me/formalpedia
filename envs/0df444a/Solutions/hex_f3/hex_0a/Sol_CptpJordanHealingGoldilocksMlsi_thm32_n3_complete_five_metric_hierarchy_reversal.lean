-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm32_n3_complete_five_metric_hierarchy_reversal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:04:21.484922+00:00
-- url     : https://prove2.me/submissions/089c0dc9-7ff2-4380-96bf-3f10857aae46

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution :
    -- (1) SLD (0): Q2 min root < 4/5
    73 * 73 < 25 * 219 ∧
    -- (2) HARM (-1/2): ALL 8 eigenvalues > 9/10 (fLin, fQ1, fQ2, fCub Descartes) AND fCub root < 19/20
    fLin (-1) 2 9 10 < 0 ∧
    fQ1 (-1) 2 9 10 < 0 ∧ 10 * (73 * 2 - 24 * 1) > 9 * 48 * 2 ∧
    fQ2 (-1) 2 9 10 < 0 ∧ 10 * (53 * 2 + 24 * 1) > 9 * 48 * 2 ∧
    fCub (-1) 2 9 10 < 0 ∧ fCubD1 (-1) 2 9 10 > 0 ∧ fCubD2 (-1) 2 9 10 < 0 ∧
    fCub (-1) 2 19 20 > 0 ∧
    -- (3) WY (-1/8): ALL 8 eigenvalues > 19/20 AND Q2 min root < 1
    fLin (-1) 8 19 20 < 0 ∧
    fQ1 (-1) 8 19 20 < 0 ∧ 20 * (73 * 8 - 24 * 1) > 19 * 48 * 8 ∧
    fQ2 (-1) 8 19 20 < 0 ∧ 20 * (53 * 8 + 24 * 1) > 19 * 48 * 8 ∧
    fCub (-1) 8 19 20 < 0 ∧ fCubD1 (-1) 8 19 20 > 0 ∧ fCubD2 (-1) 8 19 20 < 0 ∧
    512 < 825 ∧
    -- (4) KMS (-1/4): ALL 8 eigenvalues > 1 AND Q2 min root < 12/11
    fLin (-1) 4 1 1 < 0 ∧
    fQ1 (-1) 4 1 1 < 0 ∧ (73 * 4 - 24 * 1) > 48 * 4 ∧
    fQ2 (-1) 4 1 1 < 0 ∧ (53 * 4 + 24 * 1) > 48 * 4 ∧
    fCub (-1) 4 1 1 < 0 ∧ fCubD1 (-1) 4 1 1 > 0 ∧ fCubD2 (-1) 4 1 1 < 0 ∧
    2 * 73 * 73 < 121 * 123 := by
  unfold fLin fQ1 fQ2 fCub fCubD1 fCubD2
  decide
