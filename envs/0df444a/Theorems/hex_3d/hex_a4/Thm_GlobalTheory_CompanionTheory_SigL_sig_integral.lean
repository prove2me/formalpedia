-- Prove2me | Theorems.hex_3d.hex_a4.Thm_GlobalTheory_CompanionTheory_SigL_sig_integral
-- name    : GlobalTheory.CompanionTheory.SigL.sig_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:17:38.121193+00:00
-- url     : https://prove2.me/theorems/3da4c56f-b9a2-5ed0-907b-4e5a270eb21d
-- title:
--   Sig L: sig integral
-- statement:
--   The Sig L construction uses the sig integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRight.lean#L228-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRight.lean#L228-L236

import Mathlib
import Definitions.hex_de.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetBox
import Definitions.hex_27.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIdeleAbsDetUnitaryAdelicEqOne
import Definitions.hex_dc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddHaarCharLeftRightMatrixMulAdeleTensor
import Definitions.hex_5b.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRight
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SigL
variable {D : D7} {a b c r t : ℕ}

theorem GlobalTheory.CompanionTheory.SigL.sig_integral (S : Finset (Pl D)) {e : AE D} (he : e * e = e) [BorelSpace (XS D a r t e)]
    (P : Measure (Mx D a r × Mx D a t)) (Ξ : Mx D a r × Mx D a t → ℂ) (hc : Continuous Ξ)
    (h : ∀ z, (IntOff S z.1 ∧ IntOff S z.2 → Ξ z = Ξ (e • z.1, e • z.2)) ∧ (¬ (IntOff S z.1 ∧ IntOff S z.2) → Ξ z = 0)) :
    (Integrable Ξ P → Integrable (fun z : XS D a r t e => Ξ z.1) (sig S he P)) ∧
    ∫ z, Ξ z ∂P = ∫ z, Ξ z.1 ∂(sig S he P) := by sorry
