-- Prove2me | Theorems.hex_00.hex_f6.Thm_GlobalTheory_CompanionTheory_SwEisIwa_eIwa
-- name    : GlobalTheory.CompanionTheory.SwEisIwa.eIwa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:29:10.260214+00:00
-- url     : https://prove2.me/theorems/00f699a6-b462-5a50-80fc-7941fbcca7cc
-- title:
--   Sw Eis Iwa: e Iwa
-- statement:
--   The Sw Eis Iwa construction uses the e Iwa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinIwasawaEstimate.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinIwasawaEstimate.lean#L30-L31

import Mathlib
import Definitions.hex_42.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_IwasawaUnipotent_IwaU
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_a6.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinIwasawaEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr PositivityTheory.Rg.SwEis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwEisIwa

theorem GlobalTheory.CompanionTheory.SwEisIwa.eIwa : EIwa := by sorry
