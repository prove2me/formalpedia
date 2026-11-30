-- Prove2me | solution 1 for ColomboGeneralK2.pfTailIndex_eq_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @可可大小姐
-- created : 2026-11-30T00:35:29.748009+00:00
-- url     : https://prove2.me/submissions/33e710cc-b82e-4299-8e0f-e151c84e225f

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000

theorem solution {n : Nat} (i : Fin (2 * n)) :
    pfTailIndex n i = Fin.succ (Fin.succ i) := by
  ext
  rfl
