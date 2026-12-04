-- Prove2me | Theorems.hex_21.hex_3a.Thm_GlobalTheory_StabCosets_fmat_mulVec
-- name    : GlobalTheory.StabCosets.fmat_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:09:34.822447+00:00
-- url     : https://prove2.me/theorems/213ae77a-b8ac-560b-b47b-d13962050d5a
-- title:
--   Stab Cosets: fmat mul Vec
-- statement:
--   The Stab Cosets construction uses the fmat mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeGaussianSumOfLengthEqTsumStabilizerCosets.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeGaussianSumOfLengthEqTsumStabilizerCosets.lean#L124-L129

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_6c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEqStatement
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
open GlobalTheory GlobalTheory.StabCosets
open GlobalTheory.RatDiscrete IsDedekindDomain
variable (I : AutInst)
variable {I}

theorem GlobalTheory.StabCosets.fmat_mulVec {γ a} (h : IsImage I γ a) (y : Fin I.n → I.E) :
    I.fmat a.2 *ᵥ afVec I y = afVec I (γ *ᵥ y) := by sorry
