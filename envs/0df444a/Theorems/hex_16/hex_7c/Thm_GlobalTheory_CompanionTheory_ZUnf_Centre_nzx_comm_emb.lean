-- Prove2me | Theorems.hex_16.hex_7c.Thm_GlobalTheory_CompanionTheory_ZUnf_Centre_nzx_comm_emb
-- name    : GlobalTheory.CompanionTheory.ZUnf.Centre.nzx_comm_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:43:08.882026+00:00
-- url     : https://prove2.me/theorems/167c50d2-65fa-5c7a-8959-d304a96c14b7
-- title:
--   Centre: nzx comm emb
-- statement:
--   The Centre construction uses the nzx comm emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeisenbergCentreRationalForm.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeisenbergCentreRationalForm.lean#L60-L65

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_66.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingHolds
import Definitions.hex_71.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainFourierUnfolding
import Definitions.hex_74.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellCosetsHermitianParam
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCellInvariantUnipotent
import Definitions.hex_a6.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorization
import Definitions.hex_04.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinConvergent
import Definitions.hex_9e.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowD
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Definitions.hex_36.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeisenbergCentreRationalForm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS GlobalTheory.Eis GlobalTheory.CompanionTheory.SwUnf
open PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect GlobalTheory.CompanionTheory.Hypotheses₂.WeilU
open PositivityTheory.Rg.Rsw
open GlobalTheory.CompanionTheory.ZUnf GlobalTheory.Eis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZUnf GlobalTheory.CompanionTheory.ZUnf.Centre
open GlobalTheory.CompanionTheory.PcB
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}

theorem GlobalTheory.CompanionTheory.ZUnf.Centre.nzx_comm_emb (M : Maps D hn) (z : hermA D ρ) (h : G D p) :
    M.nzx z 0 * M.emb h = M.emb h * M.nzx z 0 := by sorry
