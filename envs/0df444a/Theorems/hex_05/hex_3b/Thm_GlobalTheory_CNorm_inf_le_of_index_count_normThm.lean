-- Prove2me | Theorems.hex_05.hex_3b.Thm_GlobalTheory_CNorm_inf_le_of_index_count_normThm
-- name    : GlobalTheory.CNorm.inf_le_of_index_count_normThm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:51:49.70281+00:00
-- url     : https://prove2.me/theorems/053b5d84-520b-469b-88eb-4d1793f1b315
-- title:
--   CNorm: inf le of index count norm Thm
-- statement:
--   The CNorm construction uses the inf le of index count norm Thm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SUnitMemKummerNormsOfLocalNorms.lean#L22-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SUnitMemKummerNormsOfLocalNorms.lean#L22-L57

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_8e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemPowsSUnitsChooseTStatement
import Definitions.hex_09.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FirstInequalitySUnitsPrimeDegreeStatement
import Definitions.hex_ca.hex_47.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowOfSUnitLocalPowerAtPlacesStatement
import Definitions.hex_d7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsMappingToPowersLeUnitsLocalKummerNormsStatement
import Definitions.hex_12.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdmissiblePlacesContainingPrimeSupersetMon
import Definitions.hex_ab.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowsSubgroupOfSelfSPow
import Definitions.hex_18.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsUnionSupPowersEqTopAtPlacesStatement
import Definitions.hex_bc.hex_03.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowCountPlacesNotLocalPowerLeIndexStatement
import Definitions.hex_b3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsLocalPowersAtPlacesIndexLeStatement
import Definitions.hex_bd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitMemKummerNormsOfLocalNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.inf_le_of_index_count_normThm {G : Type} [CommGroup G] (p : ℕ) (hp : 0 < p)
    (U W D N : Subgroup G) (s k t : ℕ)
    (hWD : W ≤ D) (hND : N ≤ D) (hk : k + 1 = 2 * s) (hW0 : W.index ≠ 0)
    (hW : W.index ≤ p ^ (2 * s)) (hWU : W.relIndex U = p ^ k) (hD : p ^ t ≤ D.index)
    (hN0 : N.relIndex U ≠ 0) (hN : p * N.relIndex U ≤ p ^ t) : D ⊓ U ≤ N := by sorry
