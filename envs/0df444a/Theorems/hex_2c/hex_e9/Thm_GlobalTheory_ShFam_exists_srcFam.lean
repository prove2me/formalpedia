-- Prove2me | Theorems.hex_2c.hex_e9.Thm_GlobalTheory_ShFam_exists_srcFam
-- name    : GlobalTheory.ShFam.exists_srcFam
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T02:09:54.474362+00:00
-- url     : https://prove2.me/theorems/2ce9ad79-53be-59d6-8b2a-782592ceef9e
-- title:
--   Sh Fam: exists src Fam
-- statement:
--   The Sh Fam construction uses the exists src Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CmHostRootComplexEqPmSqrt.lean#L549-L583
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CmHostRootComplexEqPmSqrt.lean#L549-L583

import Mathlib
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_3d.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_ExistsCtxOkOfPins
import Definitions.hex_0b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnfFamily
import Definitions.hex_74.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitLatticeDatumEverySignature
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumRankOne
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_b3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenFrExAndGenFromTest
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_3d.hex_82.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FnAlgClosedOfFixedPoints
import Definitions.hex_0c.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostRootComplexEqPmSqrt
import Theorems.hex_90.hex_0c.Thm_Formalism_L2_Geo_datW_N
import Theorems.hex_5e.hex_eb.Thm_Formalism_L2_Geo_datW_j
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.ShFam
variable {D : D7}
open Formalism.L2.Geo (datW datW_N datW_j)

theorem GlobalTheory.ShFam.exists_srcFam (A : Amb D)
    (hS : ∀ Dw : Datum A.H, 2 ≤ Dw.p + Dw.q → ∀ Xo : ∀ l : Level A.H, Moduli Dw l, SysEx Xo)
    (hF : OFull D) (hz : OZeta D) (pb : Fin 2 → HeightOneSpectrum (𝓞 D.host.K))
    (hpb : ∀ k, ((D.host.g k : ℕ) : 𝓞 D.host.K) ∈ (pb k).asIdeal) (ex : ℕ) (hex : 0 < ex)
    (hg : IsLargeFor A (D.host.g 0 * D.host.g 1)) (hs : IsLargeFor A (Nat.lcm (D.host.g 0 * D.host.g 1) (15 ^ ex))) :
    ∃ F : SrcFam A, F.Pinned pb ex := by sorry
