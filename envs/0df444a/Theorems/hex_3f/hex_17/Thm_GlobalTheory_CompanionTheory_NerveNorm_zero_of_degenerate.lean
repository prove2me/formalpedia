-- Prove2me | Theorems.hex_3f.hex_17.Thm_GlobalTheory_CompanionTheory_NerveNorm_zero_of_degenerate
-- name    : GlobalTheory.CompanionTheory.NerveNorm.zero_of_degenerate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:03:59.201683+00:00
-- url     : https://prove2.me/theorems/3f17ae22-19e2-577f-9828-455f127d1ced
-- title:
--   Nerve Norm: zero of degenerate
-- statement:
--   The Nerve Norm construction uses the zero of degenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChainHomotopyFiniteProjector.lean#L124-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChainHomotopyFiniteProjector.lean#L124-L131

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_8f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainHomotopyFiniteProjector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open AlgebraicTopology AlgebraicTopology.DoldKan Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NerveNorm
variable {R : Type} [CommRing R] {P : Type} [PartialOrder P]

theorem GlobalTheory.CompanionTheory.NerveNorm.zero_of_degenerate (F : Pᵒᵖ ⥤ CommAlgCat.{0} R) {m : ℕ} (g : Cn F m) {c₁ c₂ : Fin (m + 1) ⥤ Pᵒᵖ}
    (h : c₁ = c₂) {T : Pᵒᵖ} (φ : c₁.obj (Fin.last m) ⟶ T) (hT : c₂.obj (Fin.last m) = T)
    (h0 : mp F φ (g c₁) = 0) : g c₂ = 0 := by sorry
