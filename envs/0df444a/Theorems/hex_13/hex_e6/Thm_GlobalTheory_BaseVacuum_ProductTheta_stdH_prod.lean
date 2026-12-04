-- Prove2me | Theorems.hex_13.hex_e6.Thm_GlobalTheory_BaseVacuum_ProductTheta_stdH_prod
-- name    : GlobalTheory.BaseVacuum.ProductTheta.stdH_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:47:30.841584+00:00
-- url     : https://prove2.me/theorems/13e6d680-6262-5752-9d2c-7eaa477eb508
-- title:
--   Product Theta: std H prod
-- statement:
--   The Product Theta construction uses the std H prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIntertwinerProdOrthogonalBlocks.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIntertwinerProdOrthogonalBlocks.lean#L15-L19

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_bd.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerProdOrthogonalBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
open scoped BigOperators
open GlobalTheory GlobalTheory.BaseVacuum GlobalTheory.BaseVacuum.ProductTheta
variable (L : PeriodPair) {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

theorem GlobalTheory.BaseVacuum.ProductTheta.stdH_prod (x y : ι × m → ℂ) :
    stdH L (ι × m) x y = ∑ k, stdH L m (fun v => x (k, v)) (fun v => y (k, v)) := by sorry
