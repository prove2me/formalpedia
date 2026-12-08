-- Prove2me | Theorems.hex_1e.hex_18.Thm_GlobalTheory_CompanionTheory_SiegelND_SchGlue_exists_infHomeo
-- name    : GlobalTheory.CompanionTheory.SiegelND.SchGlue.exists_infHomeo
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:33:30.900477+00:00
-- url     : https://prove2.me/theorems/1e181cfd-d55f-504c-be31-2dbd3390a3f0
-- title:
--   Sch Glue: exists inf Homeo
-- statement:
--   The Sch Glue construction uses the exists inf Homeo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzFunctionSchwartzBruhat.lean#L33-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzFunctionSchwartzBruhat.lean#L33-L67

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSchwartzAOfIsSchwartzBruhat
import Definitions.hex_2d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionSchwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.SchGlue
open GlobalTheory.Published.SiegelOneVector
variable {D : D7}
set_option maxHeartbeats 1600000

theorem GlobalTheory.CompanionTheory.SiegelND.SchGlue.exists_infHomeo {θ : InfFam D} (hθ : IsInfFam θ) :
    ∃ P : (Ainf D.host.F ⊗[D.host.F] D.host.E) ≃ₜ (D.what₂.Tau → ℂ), ∀ y τ, P y τ = θ τ y := by sorry
