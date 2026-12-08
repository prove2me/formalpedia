-- Prove2me | Theorems.hex_1b.hex_8c.Thm_GlobalTheory_CompanionTheory_EisE_continuous_xiP
-- name    : GlobalTheory.CompanionTheory.EisE.continuous_xiP
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:24:23.845009+00:00
-- url     : https://prove2.me/theorems/1b8c6d88-b940-5d78-ab65-f02dd64c0b54
-- title:
--   Eis E: continuous xi P
-- statement:
--   The Eis E construction uses the continuous xi P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdNonnegReal.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdNonnegReal.lean#L83-L86

import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCutc
import Definitions.hex_0c.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdNonnegReal
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisE
variable {D : D7} {n r t a b : ℕ}
variable (V : HSp D) (b₀ : HermE D r) (hn : r + t = n)
variable {V b₀ hn}

theorem GlobalTheory.CompanionTheory.EisE.continuous_xiP {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) {Φ : Mx D V.rank n → ℂ} {η : Mx D r t → ℂ}
    (hΦ : Continuous Φ) (hη : Continuous η) : Continuous (xiP V b₀ hn Φ η) := by sorry
