-- Prove2me | Theorems.hex_40.hex_eb.Thm_GlobalTheory_CompanionTheory_PcFc_cont_nb
-- name    : GlobalTheory.CompanionTheory.PcFc.cont_nb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:07:49.294253+00:00
-- url     : https://prove2.me/theorems/40eb452b-73e8-5f50-9467-dc1ac39a9a66
-- title:
--   Pc Fc: cont nb
-- statement:
--   The Pc Fc construction uses the cont nb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialConstantFourierCoefficient.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialConstantFourierCoefficient.lean#L91-L93

import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
import Definitions.hex_3b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianIntegralBlockFubini
import Definitions.hex_56.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPartialFourierMeanStatement
import Definitions.hex_da.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodicPartialFourierMeanStatement
import Definitions.hex_4c.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqConstOfFourierCoefficientsZeroStatement
import Definitions.hex_65.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialCoefficientUnipotentMeanStatement
import Definitions.hex_df.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierCoefficientConjugationStatement
import Definitions.hex_d7.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockDiagonalNormalFormStatement
import Definitions.hex_eb.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankDirectSumHermitianLtStatement
import Definitions.hex_0d.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantFourierCoefficient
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
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcFc

theorem GlobalTheory.CompanionTheory.PcFc.cont_nb {D : D7} {n : ℕ} {F : G D n → ℂ} (hF : Continuous F) {nb : hermA D n → G D n} (hnb : IsNMap nb) (g : G D n) :
    Continuous (fun b => F (nb b * g)) := by sorry
