-- Prove2me | solution 1 for PositivityTheory.HtPt.Rh.tmul_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:22:32.989946+00:00
-- url     : https://prove2.me/submissions/3b4283a3-55dd-4a7c-862a-daec4012dac3

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_5a.hex_4a.Def_ReciprocityTheory_DualLattices_MemSupOfRestrictToSubgroupMemSq
import Definitions.hex_59.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfProdEq
import Definitions.hex_1b.hex_2d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TensorSpanLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rh
open scoped TensorProduct Kronecker
namespace PositivityTheory.HtPt.Rh
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (a : A) (y : B) :
    algebraMap A B a ⊗ₜ[A] y = (1 : B) ⊗ₜ[A] (algebraMap A B a * y) := by
  rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
end PositivityTheory.HtPt.Rh
