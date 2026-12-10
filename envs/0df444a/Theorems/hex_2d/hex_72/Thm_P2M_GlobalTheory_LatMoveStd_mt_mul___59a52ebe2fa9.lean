-- Prove2me | Theorems.hex_2d.hex_72.Thm_P2M_GlobalTheory_LatMoveStd_mt_mul___59a52ebe2fa9
-- name    : P2M_GlobalTheory_LatMoveStd_mt_mul___59a52ebe2fa9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:26:58.016287+00:00
-- url     : https://prove2.me/theorems/2d72ce1a-19ef-54b0-8e5b-d4ad45ce20ca
-- title:
--   P2 M Global Theory Lat Move Std mt mul   59a52ebe2fa9: P2 M Global Theory Lat Move Std mt mul   59a52ebe2fa9
-- statement:
--   The P2 M Global Theory Lat Move Std mt mul   59a52ebe2fa9 construction uses the P2 M Global Theory Lat Move Std mt mul   59a52ebe2fa9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryPairMapsCompletedHomLatticeOntoTranslate.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryPairMapsCompletedHomLatticeOntoTranslate.lean#L17-L19

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_c9.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StrongApproximationDecomposition
import Definitions.hex_16.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryPairMapsCompletedHomLatticeOntoTranslate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LatMoveStd
variable {D : D7}

theorem P2M_GlobalTheory_LatMoveStd_mt_mul___59a52ebe2fa9 (V : HSp D) (g g' : GA D V) : mt V (g * g') = mt V g * mt V g' := by sorry

alias «GlobalTheory».«LatMoveStd».«mt_mul''» := P2M_GlobalTheory_LatMoveStd_mt_mul___59a52ebe2fa9
