-- Prove2me | Theorems.hex_13.hex_b0.Thm_P2M_GlobalTheory_CompanionTheory_PcB_blockMatrix_zero__135968f363a5
-- name    : P2M_GlobalTheory_CompanionTheory_PcB_blockMatrix_zero__135968f363a5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T06:08:00.207434+00:00
-- url     : https://prove2.me/theorems/13b04f89-7a89-5826-9147-0f7b47ce3ab0
-- title:
--   P2 M Global Theory Companion Theory Pc B block Matrix zero  135968f363a5: P2 M Global Theory Companion Theory Pc B block Matrix zero  135968f363a5
-- statement:
--   The P2 M Global Theory Companion Theory Pc B block Matrix zero  135968f363a5 construction uses the P2 M Global Theory Companion Theory Pc B block Matrix zero  135968f363a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShiftCommutesLeviEmbedding.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShiftCommutesLeviEmbedding.lean#L17-L21

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Definitions.hex_5d.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftCommutesLeviEmbedding
import Theorems.hex_39.hex_3d.Thm_GlobalTheory_CompanionTheory_FourierN_mat_injective
import Theorems.hex_79.hex_29.Thm_GlobalTheory_SatakeWeyl_mat_injective
import Theorems.hex_e4.hex_09.Thm_GlobalTheory_VolPairExists_mat_injective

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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdUnn.Model
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcB
open GlobalTheory.CompanionTheory.FourierN (mat_injective)

theorem P2M_GlobalTheory_CompanionTheory_PcB_blockMatrix_zero__135968f363a5 {R : Type} [CommRing R] {n ρ p : ℕ} (hn : ρ + p = n) :
    bl hn (0 : Matrix (Fin ρ) (Fin ρ) R) 0 0 0 = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«PcB».«blockMatrix_zero'» := P2M_GlobalTheory_CompanionTheory_PcB_blockMatrix_zero__135968f363a5
