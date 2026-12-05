-- Prove2me | Theorems.hex_29.hex_a0.Thm_P2M_GlobalTheory_CompanionTheory_SphSupp_PsBridge_ord_zpow__394deaf7b4f8
-- name    : P2M_GlobalTheory_CompanionTheory_SphSupp_PsBridge_ord_zpow__394deaf7b4f8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:17:36.811113+00:00
-- url     : https://prove2.me/theorems/29a0a213-5915-5283-a9ec-f830a4be5446
-- title:
--   P2 M Global Theory Companion Theory Sph Supp Ps Bridge ord zpow  394deaf7b4f8: P2 M Global Theory Companion Theory Sph Supp Ps Bridge ord zpow  394deaf7b4f8
-- statement:
--   The P2 M Global Theory Companion Theory Sph Supp Ps Bridge ord zpow  394deaf7b4f8 construction uses the P2 M Global Theory Companion Theory Sph Supp Ps Bridge ord zpow  394deaf7b4f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedInPrincipalSeries.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedInPrincipalSeries.lean#L40-L45

import Mathlib
import Definitions.hex_cb.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ExponentSeparationLemma_ExponentSeparation
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalRepGLExistsSatakeParameters
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalSeriesSubquotientOfCharacters
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_47.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedInPrincipalSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.SplitWeil
open GroundTheory.Automorphic.Spherical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphSupp GlobalTheory.CompanionTheory.SphSupp.PsBridge
open ValuativeRel Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_SphSupp_PsBridge_ord_zpow__394deaf7b4f8 (x : kˣ) (m : ℤ) : ord k (x ^ m) = m * ord k x := by sorry

alias «GlobalTheory».«CompanionTheory».«SphSupp».«PsBridge».«ord_zpow'» := P2M_GlobalTheory_CompanionTheory_SphSupp_PsBridge_ord_zpow__394deaf7b4f8
