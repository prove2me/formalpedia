-- Prove2me | Theorems.hex_43.hex_a3.Thm_P2M_GlobalTheory_CompanionTheory_PcB_rat_bl__77afe23a87df
-- name    : P2M_GlobalTheory_CompanionTheory_PcB_rat_bl__77afe23a87df
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:06:02.985474+00:00
-- url     : https://prove2.me/theorems/43a3b157-0a39-54f0-9350-6374cb718e61
-- title:
--   P2 M Global Theory Companion Theory Pc B rat bl  77afe23a87df: P2 M Global Theory Companion Theory Pc B rat bl  77afe23a87df
-- statement:
--   The P2 M Global Theory Companion Theory Pc B rat bl  77afe23a87df construction uses the P2 M Global Theory Companion Theory Pc B rat bl  77afe23a87df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialConstantTermBound.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialConstantTermBound.lean#L170-L172

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Theorems.hex_56.hex_86.Thm_GlobalTheory_CompanionTheory_FourierN_blk4_map_alt
import Theorems.hex_79.hex_88.Thm_GlobalTheory_CompanionTheory_FourierN_continuous_halfTr
import Theorems.hex_ee.hex_bb.Thm_GlobalTheory_CompanionTheory_FourierN_exists_compact_cover
import Theorems.hex_39.hex_3d.Thm_GlobalTheory_CompanionTheory_FourierN_mat_injective
import Theorems.hex_79.hex_29.Thm_GlobalTheory_SatakeWeyl_mat_injective
import Theorems.hex_e4.hex_09.Thm_GlobalTheory_VolPairExists_mat_injective
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcB
open GlobalTheory.CompanionTheory.FourierN (mat_injective continuous_halfTr blk4_map_alt exists_compact_cover)
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}

theorem P2M_GlobalTheory_CompanionTheory_PcB_rat_bl__77afe23a87df (hn : ρ + p = n) (a : Matrix (Fin ρ) (Fin ρ) D.host.E) (b : Matrix (Fin ρ) (Fin p) D.host.E)
    (c : Matrix (Fin p) (Fin ρ) D.host.E) (d : Matrix (Fin p) (Fin p) D.host.E) :
    rat (D := D) (bl hn a b c d) = bl hn (rat a) (rat b) (rat c) (rat d) := by sorry

alias «GlobalTheory».«CompanionTheory».«PcB».«rat_bl'» := P2M_GlobalTheory_CompanionTheory_PcB_rat_bl__77afe23a87df
