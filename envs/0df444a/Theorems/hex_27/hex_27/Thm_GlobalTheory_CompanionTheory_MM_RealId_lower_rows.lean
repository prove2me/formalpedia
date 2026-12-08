-- Prove2me | Theorems.hex_27.hex_27.Thm_GlobalTheory_CompanionTheory_MM_RealId_lower_rows
-- name    : GlobalTheory.CompanionTheory.MM.RealId.lower_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T07:04:08.954042+00:00
-- url     : https://prove2.me/theorems/272709f7-4ea6-59d8-8caf-4e7d40f853de
-- title:
--   Real Id: lower rows
-- statement:
--   The Real Id construction uses the lower rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanHeightDeterminantFormula.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanHeightDeterminantFormula.lean#L14-L21

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_26.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanHeightDeterminantFormula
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM GlobalTheory.CompanionTheory.MM.RealId

theorem GlobalTheory.CompanionTheory.MM.RealId.lower_rows {n : ℕ} (p q r s : Matrix (Fin n) (Fin n) ℂ)
    (h : blk4 p q r s * (blk4 p q r s)ᴴ = 1) : r * rᴴ + s * sᴴ = 1 := by sorry
