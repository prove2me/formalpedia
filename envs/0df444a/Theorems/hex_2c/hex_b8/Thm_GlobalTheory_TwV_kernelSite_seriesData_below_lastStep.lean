-- Prove2me | Theorems.hex_2c.hex_b8.Thm_GlobalTheory_TwV_kernelSite_seriesData_below_lastStep
-- name    : GlobalTheory.TwV.kernelSite_seriesData_below_lastStep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:13:29.579582+00:00
-- url     : https://prove2.me/theorems/2cb87904-2b83-56e2-8588-d6ef40ced8bd
-- title:
--   Tw V: kernel Site series Data below last Step
-- statement:
--   The Tw V construction uses the kernel Site series Data below last Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteSeriesDataBelowLastStep.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteSeriesDataBelowLastStep.lean#L20-L34

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_2e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LamPosGOfLamPos
import Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitDetFrameMatrixOfCharts
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalLocalBasesCarryWittLatticesStatement
import Definitions.hex_9a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteFiniteDataLevelPosBadPrimeFactorsStatement
import Definitions.hex_e5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteResidueCharNotMemBadPrimesStatement
import Definitions.hex_98.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteBaseDatumIntegralOffBadPrimesStatement
import Definitions.hex_bc.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteSeriesDataBelowLastStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV

theorem GlobalTheory.TwV.kernelSite_seriesData_below_lastStep : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S =>
    J.Dict std → S.Pair → S.Pos → S.Scal → S.K1) := by sorry
