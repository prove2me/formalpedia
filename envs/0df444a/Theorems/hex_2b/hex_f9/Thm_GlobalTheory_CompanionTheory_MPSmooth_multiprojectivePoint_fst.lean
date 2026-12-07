-- Prove2me | Theorems.hex_2b.hex_f9.Thm_GlobalTheory_CompanionTheory_MPSmooth_multiprojectivePoint_fst
-- name    : GlobalTheory.CompanionTheory.MPSmooth.multiprojectivePoint_fst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:56:39.657113+00:00
-- url     : https://prove2.me/theorems/2bf9ed4b-cd2c-559c-ac9b-411a256bc76e
-- title:
--   MPSmooth: multiprojective Point fst
-- statement:
--   The MPSmooth construction uses the multiprojective Point fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiprojectiveChartHolomorphicCoordinates.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiprojectiveChartHolomorphicCoordinates.lean#L44-L47

import Mathlib
import Definitions.hex_3d.hex_55.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_c5.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapPrBPtMP
import Definitions.hex_12.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnEvProd
import Definitions.hex_3d.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnEvPtP
import Definitions.hex_18.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectiveChartHolomorphicCoordinates
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPSmooth
variable {m : ℕ} {n : Fin (m + 1) → ℕ}

theorem GlobalTheory.CompanionTheory.MPSmooth.multiprojectivePoint_fst {m : ℕ} (n : Fin (m + 2) → ℕ) (c : ∀ k, Bk n k) (z : (Σ k, Bk n k) → ℂ) :
    (multiprojectivePoint c z).1 ≫ pullback.fst (PSpace.str ℤ (n 0)) (mpStr ℤ m (Fin.tail n)) =
      (ptP (n 0) (c 0) (fun i => z ⟨0, i⟩)).1 := by sorry
