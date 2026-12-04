-- Prove2me | Theorems.hex_29.hex_b6.Thm_GlobalTheory_CompanionTheory_TowerAcr_map_map
-- name    : GlobalTheory.CompanionTheory.TowerAcr.map_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:53:32.840358+00:00
-- url     : https://prove2.me/theorems/29b64a33-89df-5388-8621-ae22799f20fa
-- title:
--   Tower Acr: map map
-- statement:
--   The Tower Acr construction uses the map map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootExtensionLift.lean#L186-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootExtensionLift.lean#L186-L189

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_b5.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingUniversalPropertyStatement
import Definitions.hex_a8.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleLiftingOfNilIdeal
import Definitions.hex_46.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLift
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerAcr

theorem GlobalTheory.CompanionTheory.TowerAcr.map_map {G : CommRingCat.{0} ⥤ Type} {B₀ B₁ B₂ : Type} [CommRing B₀] [CommRing B₁] [CommRing B₂]
    (f : B₀ →+* B₁) (g : B₁ →+* B₂) (y : G.obj (CommRingCat.of B₀)) :
    G.map (CommRingCat.ofHom g) (G.map (CommRingCat.ofHom f) y) = G.map (CommRingCat.ofHom (g.comp f)) y := by sorry
