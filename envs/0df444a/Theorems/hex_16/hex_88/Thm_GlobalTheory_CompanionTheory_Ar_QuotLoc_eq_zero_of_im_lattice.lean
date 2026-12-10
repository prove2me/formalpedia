-- Prove2me | Theorems.hex_16.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_QuotLoc_eq_zero_of_im_lattice
-- name    : GlobalTheory.CompanionTheory.Ar.QuotLoc.eq_zero_of_im_lattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T08:21:42.193633+00:00
-- url     : https://prove2.me/theorems/1688151b-4b10-5416-9b12-8351e81b5fdd
-- title:
--   Quot Loc: eq zero of im lattice
-- statement:
--   The Quot Loc construction uses the eq zero of im lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalNearBoundary.lean#L79-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalNearBoundary.lean#L79-L102

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_2e.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimitStatement
import Definitions.hex_9a.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLogPeriodFamilyStatement
import Definitions.hex_1a.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExpLogCoverBoundStatement
import Definitions.hex_5c.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartFactorsThroughStatement
import Definitions.hex_a7.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDvrThroughDiscPointStatement
import Definitions.hex_d2.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolarizedAbelianPartPrincipalStatement
import Definitions.hex_75.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifPeriodMatrixLeftStatement
import Definitions.hex_c6.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDerivAt0ZeroOfFixed
import Definitions.hex_77.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifPeriodMatrixMiddleStatement
import Definitions.hex_ae.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifPeriodMatrixRightStatement
import Definitions.hex_ca.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalNearBoundary
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotLoc

theorem GlobalTheory.CompanionTheory.Ar.QuotLoc.eq_zero_of_im_lattice {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (Λ : Submodule ℤ (Fin g → ℂ))
    (hfull : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤)
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re) (p : Fin g → ℂ)
    (h : ∀ q ∈ Λ, (p ⬝ᵥ Hm *ᵥ star q).im = 0) : p = 0 := by sorry
