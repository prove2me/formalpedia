-- Prove2me | solution 1 for GlobalTheory.ChainOnto.FlagModel.ch_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:04:14.63237+00:00
-- url     : https://prove2.me/submissions/dea120cf-2baa-4397-869e-eb59a8c5d7fc

import Mathlib
import Definitions.hex_4f.hex_89.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TowerIsChain
import Definitions.hex_89.hex_70.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevelLawOfPairLaw
import Theorems.hex_1b.hex_0d.Thm_GlobalTheory_ChainOnto_FlagModel_inFlag_one
import Theorems.hex_5e.hex_42.Thm_GlobalTheory_ChainOnto_FlagModel_ch_ne_zero
import Theorems.hex_a0.hex_a7.Thm_GlobalTheory_ChainOnto_FlagModel_ch_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.FlagModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {c : Com D} {s s' : PiLocalization₂ D}
namespace GlobalTheory.ChainOnto.FlagModel
theorem _root_.solution : s.ch 1 = 1 := by
  have h := ch_mul (s := s) inFlag_one inFlag_one
  rw [mul_one] at h
  exact (mul_eq_left₀ (ch_ne_zero _)).1 h.symm
end GlobalTheory.ChainOnto.FlagModel
