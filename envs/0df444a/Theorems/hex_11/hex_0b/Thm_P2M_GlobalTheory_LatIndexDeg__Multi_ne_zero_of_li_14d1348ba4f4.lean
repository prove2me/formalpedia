-- Prove2me | Theorems.hex_11.hex_0b.Thm_P2M_GlobalTheory_LatIndexDeg__Multi_ne_zero_of_li_14d1348ba4f4
-- name    : P2M_GlobalTheory_LatIndexDeg__Multi_ne_zero_of_li_14d1348ba4f4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:25.073023+00:00
-- url     : https://prove2.me/theorems/110b7a14-4a4c-5dfc-b679-52bd62baf03e
-- title:
--   P2 M Global Theory Lat Index Deg  Multi ne zero of li 14d1348ba4f4: P2 M Global Theory Lat Index Deg  Multi ne zero of li 14d1348ba4f4
-- statement:
--   The P2 M Global Theory Lat Index Deg  Multi ne zero of li 14d1348ba4f4 construction uses the P2 M Global Theory Lat Index Deg  Multi ne zero of li 14d1348ba4f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDegreeEqSublatticeDegreeAddLogIndex.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDegreeEqSublatticeDegreeAddLogIndex.lean#L16-L32

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGramOneZero
import Definitions.hex_00.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDegreeEqSublatticeDegreeAddLogIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatIndexDeg
open NumberField IsDedekindDomain ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.FlatCM
open scoped nonZeroDivisors
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem P2M_GlobalTheory_LatIndexDeg__Multi_ne_zero_of_li_14d1348ba4f4 {m : ℕ} (v : Fin m → V) (hv : LinearIndependent K v) :
    exteriorPower.ιMulti K m v ≠ 0 := by sorry

alias «GlobalTheory».«LatIndexDeg».«ιMulti_ne_zero_of_li» := P2M_GlobalTheory_LatIndexDeg__Multi_ne_zero_of_li_14d1348ba4f4
