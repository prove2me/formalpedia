-- Prove2me | Theorems.hex_45.hex_33.Thm_GlobalTheory_EigRam_isRQ_of_nonunit
-- name    : GlobalTheory.EigRam.isRQ_of_nonunit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:37:09.658702+00:00
-- url     : https://prove2.me/theorems/453314b0-05d2-5df3-bfef-4daf2c197ece
-- title:
--   Eig Ram: is RQ of nonunit
-- statement:
--   The Eig Ram construction uses the is RQ of nonunit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsRamifiedEigenLiftsOfChartDirections.lean#L121-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsRamifiedEigenLiftsOfChartDirections.lean#L121-L141

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
import Definitions.hex_79.hex_11.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamLift
import Definitions.hex_50.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamVal
import Definitions.hex_f9.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamData
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBound
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRingOfIntegersLift
import Definitions.hex_9b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRamifiedEigenLiftsOfChartDirections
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
open GlobalTheory GlobalTheory.EigRam
open NumberField IsLocalRing UniqueFactorizationMonoid Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf

theorem GlobalTheory.EigRam.isRQ_of_nonunit {V k : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V] [Field k]
    [Algebra V k] [Algebra ℚ k] [IsFractionRing V k] (N : ℕ) (hN0 : N ≠ 0) (hNu : ¬ IsUnit (N : V)) :
    TB.IsRQ (R := V) k := by sorry
