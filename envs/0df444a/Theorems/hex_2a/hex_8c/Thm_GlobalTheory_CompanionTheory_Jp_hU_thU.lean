-- Prove2me | Theorems.hex_2a.hex_8c.Thm_GlobalTheory_CompanionTheory_Jp_hU_thU
-- name    : GlobalTheory.CompanionTheory.Jp.hU_thU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:46:07.053094+00:00
-- url     : https://prove2.me/theorems/2a8c3326-aa6d-552e-8dc0-e04bd22c9c38
-- title:
--   Jp: h U th U
-- statement:
--   The Jp construction uses the h U th U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitPlaceRankCutOfAlternative.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitPlaceRankCutOfAlternative.lean#L31-L36

import Mathlib
import Definitions.hex_aa.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KvFintype
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveLocalUnitaryToGLStatement
import Definitions.hex_76.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemMaximalCompactIffIntegralImageStatement
import Definitions.hex_c9.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusUpperParabolicLocalStatement
import Definitions.hex_e3.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalizedValuationUniformizerStatement
import Definitions.hex_1b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalImageOfUnipotentElementStatement
import Definitions.hex_73.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveReductionMaximalCompactStatement
import Definitions.hex_49.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGlobalHermitianLocalApproximationStatement
import Definitions.hex_b9.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterPairingLocalHermitianStatement
import Definitions.hex_00.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumCharacterOrthogonalityMatricesStatement
import Definitions.hex_ac.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankResidueLeRankGenericStatement
import Definitions.hex_fa.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfCharacterTrivialOnLatticeStatement
import Definitions.hex_41.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsResidueCharacterOfConductorStatement
import Definitions.hex_bc.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceRankCutOfAlternative
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm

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
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp

theorem GlobalTheory.CompanionTheory.Jp.hU_thU (D : D7) (n : ℕ) (v : Pl D) (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
    (g : GLoc D.sp.cm.sig (Jst D n) v) :
    hU D n v τ (thU D n v τ g) = GlobalTheory.LocIntw.hgtUp _ D.sp.cm.sig (Jst D n) (absEv D.host.F D.host.E v)
      (GlobalTheory.LocIntw.KUpFin D.sp.cm.sig (Jst D n) v) g := by sorry
