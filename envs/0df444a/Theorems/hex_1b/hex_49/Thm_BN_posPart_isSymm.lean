-- Prove2me | Theorems.hex_1b.hex_49.Thm_BN_posPart_isSymm
-- name    : BN.posPart_isSymm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:01:51.00967+00:00
-- url     : https://prove2.me/theorems/1b4948b6-9c2f-5f56-b53d-0def11a6fe42
-- title:
--   BN: pos Part is Symm
-- statement:
--   The BN construction uses the pos Part is Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L502-L505
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L502-L505

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem BN.posPart_isSymm {X : Matrix V V ℝ} (hX : X.IsSymm) :
    (posPart X).IsSymm := by sorry
