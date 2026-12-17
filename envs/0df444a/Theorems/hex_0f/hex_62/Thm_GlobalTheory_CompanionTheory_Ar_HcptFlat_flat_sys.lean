-- Prove2me | Theorems.hex_0f.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_HcptFlat_flat_sys
-- name    : GlobalTheory.CompanionTheory.Ar.HcptFlat.flat_sys
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:53:49.888612+00:00
-- url     : https://prove2.me/theorems/0f62dbe1-8acb-563e-a97e-0341a0775b8d
-- title:
--   Hcpt Flat: flat sys
-- statement:
--   The Hcpt Flat construction uses the flat sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptBaseChangeCompatible.lean#L116-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptBaseChangeCompatible.lean#L116-L142

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_da.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OmegaLatticeDominantCompatStatement
import Definitions.hex_ac.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompatStatement
import Definitions.hex_0a.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionIntegrallyClosedStatement
import Definitions.hex_db.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherianStatement
import Definitions.hex_5b.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NotInFibreOfIsUnit
import Definitions.hex_44.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeVectorBundlePullbackStatement
import Definitions.hex_42.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMapStatement
import Definitions.hex_c4.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackActionStatement
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionPullbackStatement
import Definitions.hex_06.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapOfFieldExtensionStatement
import Definitions.hex_52.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceFieldExtensionStatement
import Definitions.hex_69.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeStableUnderActionStatement
import Definitions.hex_99.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralElementRegularStatement
import Definitions.hex_a9.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentIdealLocalGeneratorStatement
import Definitions.hex_a6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentScaledLatticeExtensionStatement
import Definitions.hex_cf.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemePointObjectStatement
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleIffOfIsReduced
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_5f.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateOmegaCoherentStatement
import Definitions.hex_82.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundleStatement
import Definitions.hex_47.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairingStatement
import Definitions.hex_bb.hex_87.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HodgeComponentFactorPoint
import Definitions.hex_29.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointNormalCoords
import Definitions.hex_99.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointComponentLocalRing
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_a4.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptBaseChangeCompatible
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HcptFlat

theorem GlobalTheory.CompanionTheory.Ar.HcptFlat.flat_sys {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (hφ : φ.Flat) {κ Ix Mx : Type} [Fintype κ] [Fintype Ix]
    [Fintype Mx] [DecidableEq κ] [DecidableEq Ix] [DecidableEq Mx] (P : κ → Ix → R) (Q : Mx → Ix → R) (d : R) (x : Ix → R')
    (z : Mx → R') (h1 : ∀ q, ∑ l, φ (P q l) * x l = 0) (h2 : ∀ a, ∑ l, φ (Q a l) * x l + φ d * z a = 0) :
    ∃ (s : ℕ) (c : Fin s → R') (y : Fin s → Ix → R) (v : Fin s → Mx → R), (∀ n q, ∑ l, P q l * y n l = 0) ∧
      (∀ n a, ∑ l, Q a l * y n l + d * v n a = 0) ∧ (∀ l, x l = ∑ n, c n * φ (y n l)) ∧
      ∀ a, z a = ∑ n, c n * φ (v n a) := by sorry
