-- Prove2me | Theorems.hex_2c.hex_a0.Thm_GlobalTheory_Mem_R3_Rw_UntwSat_isBaseEnlargementFixedCoefField_of_same_fields
-- name    : GlobalTheory.Mem.R3.Rw.UntwSat.isBaseEnlargementFixedCoefField_of_same_fields
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T07:31:57.669573+00:00
-- url     : https://prove2.me/theorems/2ca039f6-2f5b-517a-b596-7759334316f0
-- title:
--   Untw Sat: is Base Enlargement Fixed Coef Field of same fields
-- statement:
--   The Untw Sat construction uses the is Base Enlargement Fixed Coef Field of same fields property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UntwistedAdelicDataSaturatedOverFixedField.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UntwistedAdelicDataSaturatedOverFixedField.lean#L37-L45

import Mathlib
import Definitions.hex_ee.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBaseEnlargementFixedCoefFieldOfCoeffEnlargemen
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
import Definitions.hex_a1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBelowOfRange
import Definitions.hex_54.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGIs
import Definitions.hex_d2.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharMemF0Primes
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformNormalisedAdelicSeedsStatement
import Definitions.hex_71.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlacesOverFixedFieldSameCoefficientPlaceStatement
import Definitions.hex_42.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharEqOfOverOne
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UntwistedAdelicDataSaturatedOverFixedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.UntwSat

theorem GlobalTheory.Mem.R3.Rw.UntwSat.isBaseEnlargementFixedCoefField_of_same_fields {B₀ B : Base} (hP : B₀.toPre = B.toPre) (hKs : B₀.KsC = B.KsC) (hLL : B₀.LLC ≤ B.fixedCoefficientFieldInComplex) : Enl0 B₀ B := by sorry
