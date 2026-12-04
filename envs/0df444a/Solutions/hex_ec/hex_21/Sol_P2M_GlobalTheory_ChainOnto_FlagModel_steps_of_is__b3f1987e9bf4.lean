-- Prove2me | solution 1 for P2M_GlobalTheory_ChainOnto_FlagModel_steps_of_is__b3f1987e9bf4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:06:30.97965+00:00
-- url     : https://prove2.me/submissions/ecbbf48b-41a9-417f-9f5d-9a4dbb0dba22

import Mathlib
import Definitions.hex_4f.hex_89.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TowerIsChain
import Definitions.hex_89.hex_70.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevelLawOfPairLaw
import Theorems.hex_00.hex_90.Thm_GlobalTheory_ChainOnto_FlagModel_steps_of_is
import Theorems.hex_15.hex_2e.Thm_GlobalTheory_ChainOnto_FlagModel_q_empty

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
theorem _root_.solution (W : GlobalTheory.Core.Rk.Tower D) (hW : W.Is) :
    (∀ k, k + 1 < D.R.m → (stepY W k).Is (k + 1)) ∧ (stepX W).Is D.R.m := steps_of_is W hW (q_empty W hW)
end GlobalTheory.ChainOnto.FlagModel
