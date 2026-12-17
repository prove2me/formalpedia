-- Prove2me | Theorems.hex_14.hex_d2.Thm_GlobalTheory_FieldPair_Place_isPrimeOf_map_iff
-- name    : GlobalTheory.FieldPair.Place.isPrimeOf_map_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:26:16.665833+00:00
-- url     : https://prove2.me/theorems/14d29666-1e9a-55dd-a4e8-06d7e5ba068d
-- title:
--   Place: is Prime Of map iff
-- statement:
--   The Place construction uses the is Prime Of map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KltOfAdjunctionKltLocalModel.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KltOfAdjunctionKltLocalModel.lean#L36-L47

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc
import Definitions.hex_72.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjectiveVarietyOfIsLocalRingOfVarietyPoiStatement
import Definitions.hex_d8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairDataStatement
import Definitions.hex_4c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPlaceEquivOfRingEquivOverConstantsStatement
import Definitions.hex_06.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KltAlongPlaceNeighboursRingEquivStatement
import Definitions.hex_4a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrdQEqOrdDivOfRationalCombinationStatement
import Definitions.hex_0b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InversionOfAdjunctionProjStatement
import Definitions.hex_16.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverLocallyOfFiniteType
import Definitions.hex_a4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KltOfAdjunctionKltLocalModel
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_3d.hex_e4.Thm_GlobalTheory_DetExtendZero_IsExtValue_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open GlobalTheory GlobalTheory.FieldPair
variable {k K K' : Type} [Field k] [Field K] [Field K'] {c : k →+* K} {c' : k →+* K'}

theorem GlobalTheory.FieldPair.Place.isPrimeOf_map_iff (e : K ≃+* K') (E : Place c) (E' : Place c')
    (hring : ∀ a, e a ∈ E'.ring ↔ a ∈ E.ring) (hord : ∀ a, E'.ord (e a) = E.ord a)
    (R : Subring K) : E'.IsPrimeOf (R.map e.toRingHom) ↔ E.IsPrimeOf R := by sorry
