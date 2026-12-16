-- Prove2me | solution 1 for GlobalTheory.LocAcyc.keyLocal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:32:55.059542+00:00
-- url     : https://prove2.me/submissions/3bfc42ec-e146-4018-8287-65fa7fd9c1aa

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_e1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialGenericFibreOfStrictHenselClosedFibStatement
import Definitions.hex_11.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialClosedPointsOfOriginClosedFibreStatement
import Definitions.hex_78.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyGenericOfKeyClosedPtsStatement
import Definitions.hex_49.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialStrictHenselisationOriginStatement
import Definitions.hex_4e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivial
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.LocAcyc
namespace GlobalTheory.LocAcyc
theorem _root_.solution (h1 : KeyClosedPts) (h2 : KeyGeneric) : KeyLocal := by
  intro T O _ _ _ _ _ _ _ _ hA P _ φ hφ hsh hP _ q hq hu
  by_cases h : P = (maximalIdeal T).map (Polynomial.C : T →+* Polynomial T)
  · exact h2 T O hA P φ hφ hsh hP h q hq hu
  · exact h1 T O hA P φ hφ hsh hP h q hq hu
end GlobalTheory.LocAcyc
