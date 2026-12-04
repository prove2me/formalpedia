-- Prove2me | Theorems.hex_2f.hex_4d.Thm_GlobalTheory_CompanionTheory_EisUnfold_Period_tsum_cellTerm_add_rat
-- name    : GlobalTheory.CompanionTheory.EisUnfold.Period.tsum_cellTerm_add_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:59:14.137488+00:00
-- url     : https://prove2.me/theorems/2f4d623e-c393-57b7-bc85-9f4047ac8f2d
-- title:
--   Period: tsum cell Term add rat
-- statement:
--   The Period construction uses the tsum cell Term add rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSumPartialFourierUnfolding.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSumPartialFourierUnfolding.lean#L54-L65

import Mathlib
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
import Definitions.hex_7a.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslate
import Definitions.hex_5e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSumPartialFourierUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisUnfold GlobalTheory.CompanionTheory.EisUnfold.Period
variable {D : D7}

theorem GlobalTheory.CompanionTheory.EisUnfold.Period.tsum_cellTerm_add_rat : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsCharAF D.host.F ψ → ∀ (V : HSp D) (r s : ℕ)
    (b : Matrix (Fin r) (Fin r) D.host.E) (a : Matrix (Fin (r + s)) (Fin (r + s)) D.host.E) (Φ : Mx D V.rank (r + s) → ℂ)
    (p₀ : Matrix (Fin V.rank) (Fin r) D.host.E) (q₀ : Matrix (Fin V.rank) (Fin s) D.host.E)
    (y₁ : Mx D V.rank r) (y₂ : Mx D V.rank s),
    ∑' pq : Matrix (Fin V.rank) (Fin r) D.host.E × Matrix (Fin V.rank) (Fin s) D.host.E,
        cellTerm ψ V b a Φ pq.1 pq.2 (y₁ + rat p₀) (y₂ + rat q₀) =
      ∑' pq : Matrix (Fin V.rank) (Fin r) D.host.E × Matrix (Fin V.rank) (Fin s) D.host.E,
        cellTerm ψ V b a Φ pq.1 pq.2 y₁ y₂ := by sorry
