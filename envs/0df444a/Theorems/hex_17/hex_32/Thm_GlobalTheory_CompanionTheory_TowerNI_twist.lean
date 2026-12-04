-- Prove2me | Theorems.hex_17.hex_32.Thm_GlobalTheory_CompanionTheory_TowerNI_twist
-- name    : GlobalTheory.CompanionTheory.TowerNI.twist
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:45:24.273755+00:00
-- url     : https://prove2.me/theorems/17328e9c-6b1b-5505-aff6-a48f68027613
-- title:
--   Tower NI: twist
-- statement:
--   The Tower NI construction uses the twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemMapBasis.lean#L19-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemMapBasis.lean#L19-L47

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Definitions.hex_5a.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemSpanOfEtale
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubSubSmulEqZeroOfSmulEqZero
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_0c.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastIsUnit
import Definitions.hex_55.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftToThickening
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_57.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLiftStatement
import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemMapBasis
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerNI

theorem GlobalTheory.CompanionTheory.TowerNI.twist {Λ D : Type} [CommRing Λ] [CommRing D] (i : Λ →+* D) (hf : i.Flat) (g : D →+* D)
    (hgi : g.comp i = i) (χ w ξ μ : Λ) (hμ : μ = (χ - 1) * w * ξ) (hξ : IsNilpotent ξ)
    (hg : ∀ z, g z - z ∈ Ideal.span {i μ}) :
    (∀ x, i χ * g x = x → i μ * x = 0) ∧ ∀ 𝔞 : Ideal Λ, ∀ x ∈ 𝔞.map i,
      ∃ y ∈ (Ideal.span {ξ} * 𝔞).map i, i χ * g y - y = i μ * x := by sorry
