-- Prove2me | Theorems.hex_0d.hex_7a.Thm_P2M_GlobalTheory_CompanionTheory_MPSmooth_differentiableOn_eval__ratio_2b3cd35b3083
-- name    : P2M_GlobalTheory_CompanionTheory_MPSmooth_differentiableOn_eval__ratio_2b3cd35b3083
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:23:07.997845+00:00
-- url     : https://prove2.me/theorems/0d7a47ad-3ff3-5b64-880e-ab8addf87972
-- title:
--   P2 M Global Theory Companion Theory MPSmooth differentiable On eval  ratio 2b3cd35b3083: P2 M Global Theory Companion Theory MPSmooth differentiable On eval  ratio 2b3cd35b3083
-- statement:
--   The P2 M Global Theory Companion Theory MPSmooth differentiable On eval  ratio 2b3cd35b3083 construction uses the P2 M Global Theory Companion Theory MPSmooth differentiable On eval  ratio 2b3cd35b3083 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnEvPtP.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnEvPtP.lean#L20-L41

import Mathlib
import Definitions.hex_3d.hex_55.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_c5.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapPrBPtMP
import Definitions.hex_3d.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnEvPtP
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

theorem P2M_GlobalTheory_CompanionTheory_MPSmooth_differentiableOn_eval__ratio_2b3cd35b3083 (N : ℕ) (c : Fin (N + 1))
    (p : MvPolynomial {j : Fin (N + 1) // j ≠ c} ℤ) :
    DifferentiableOn ℂ (fun w : Fin (N + 1) → ℂ =>
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun j : {j // j ≠ c} => w j.1 / w c) p)
      {w | w c ≠ 0} := by sorry

alias «GlobalTheory».«CompanionTheory».«MPSmooth».«differentiableOn_eval₂_ratio» := P2M_GlobalTheory_CompanionTheory_MPSmooth_differentiableOn_eval__ratio_2b3cd35b3083
