-- Prove2me | Theorems.hex_1c.hex_56.Thm_GlobalTheory_StdUnn_continuous_mat_pt_inv
-- name    : GlobalTheory.StdUnn.continuous_mat_pt_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:02:52.931013+00:00
-- url     : https://prove2.me/theorems/1c5620e9-2a7b-5f06-83ed-8aeabaf58e34
-- title:
--   Std Unn: continuous mat pt inv
-- statement:
--   The Std Unn construction uses the continuous mat pt inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousStandardUnitaryChartAndSymm.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousStandardUnitaryChartAndSymm.lean#L15-L16

import Mathlib
import Definitions.hex_c2.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_f1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledBasisSkewColumnMatrixGramInverse
import Definitions.hex_96.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousStandardUnitaryChartAndSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdUnn

theorem GlobalTheory.StdUnn.continuous_mat_pt_inv (D : D7) (n : ℕ) : Continuous (fun g : G D n => mat g⁻¹) := by sorry
