-- Prove2me | Theorems.hex_0c.hex_24.Thm_GlobalTheory_CoverDS_hasTypes_of_hasParam_of_group
-- name    : GlobalTheory.CoverDS.hasTypes_of_hasParam_of_group
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:47:49.705897+00:00
-- url     : https://prove2.me/theorems/0c246da0-2209-5517-905d-8127b31be3a8
-- title:
--   Cover DS: has Types of has Param of group
-- statement:
--   The Cover DS construction uses the has Types of has Param of group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HasDiscreteSeriesKTypesOfHasParamCover.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HasDiscreteSeriesKTypesOfHasParamCover.lean#L17-L29

import Mathlib
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_88.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDiscreteSeriesKTypesCoverOfFactorsThroughCoveStatement
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDiscreteSeriesKTypesOfSqrtDetTwistStatement
import Definitions.hex_a6.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDiscreteSeriesKTypesOfHasParamCover
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta Matrix GlobalTheory.RealPar GlobalTheory.CoverDS
open GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters (SignedPar IsDSPar)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsWtOn IsKTypeOf IsDS IsSqIntOn UJset)
open GlobalTheory GlobalTheory.CoverDS

theorem GlobalTheory.CoverDS.hasTypes_of_hasParam_of_group : GlobalTheory.Dec.LowKMultOne → GlobalTheory.Dec.KTypesAbove → GlobalTheory.Dec.DSInfChar →
    ∀ (p q : ℕ), 1 ≤ p + q → ∀ (T : GrpData p q) (R : DSRep T) (lam : Ix p q → ℚ),
      IsParam lam → HasParam R lam → HasTypes R lam := by sorry
