-- Prove2me | Theorems.hex_40.hex_f1.Thm_GlobalTheory_StdUnn_Model_JR_Jst
-- name    : GlobalTheory.StdUnn.Model.JR_Jst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:34:38.160567+00:00
-- url     : https://prove2.me/theorems/40f1b53d-5e34-5266-b5d9-5ce681baee0f
-- title:
--   Model: JR Jst
-- statement:
--   The Model construction uses the JR Jst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/AdelicConjTransposeBlockMatrixTwoByTwoFin.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/AdelicConjTransposeBlockMatrixTwoByTwoFin.lean#L37-L41

import Mathlib
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Definitions.hex_09.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AllHypothesesInhabited_2cb8bcb89ae81f05
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.Model
variable {D : D7} {n : ℕ}

theorem GlobalTheory.StdUnn.Model.JR_Jst : (JR (AF D.host.F) (Jst D n) : Mx D (n + n) (n + n)) = blk4 0 1 (-1) 0 := by sorry
