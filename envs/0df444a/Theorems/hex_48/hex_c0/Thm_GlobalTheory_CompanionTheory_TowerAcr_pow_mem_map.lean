-- Prove2me | Theorems.hex_48.hex_c0.Thm_GlobalTheory_CompanionTheory_TowerAcr_pow_mem_map
-- name    : GlobalTheory.CompanionTheory.TowerAcr.pow_mem_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:19:05.055571+00:00
-- url     : https://prove2.me/theorems/48c088df-9a50-51f8-811a-b678739e828d
-- title:
--   Tower Acr: pow mem map
-- statement:
--   The Tower Acr construction uses the pow mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootExtensionLift.lean#L40-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootExtensionLift.lean#L40-L71

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_b5.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingUniversalPropertyStatement
import Definitions.hex_a8.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleLiftingOfNilIdeal
import Definitions.hex_46.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLift
import Theorems.hex_c3.hex_48.Thm_GlobalTheory_CompanionTheory_AcrUniv_pow_mem_map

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

theorem GlobalTheory.CompanionTheory.TowerAcr.pow_mem_map {Λ E : Type} [CommRing Λ] [CommRing E] {l : ℕ} (hl : l.Prime) (h : Λ →+* E) (P : Ideal Λ)
    (hP : ∀ x ∈ P, x ^ l ∈ Ideal.span {(l : Λ)}) : ∀ u ∈ P.map h, u ^ l ∈ Ideal.span {(l : E)} := by sorry
