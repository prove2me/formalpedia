-- Prove2me | Theorems.hex_3e.hex_25.Thm_GlobalTheory_T_normInf_isometryConj_le_const_mul
-- name    : GlobalTheory.T.normInf_isometryConj_le_const_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:07:54.315721+00:00
-- url     : https://prove2.me/theorems/3e25e0f0-0c45-5f0b-b3e5-b318435c6bb9
-- title:
--   T: norm Inf isometry Conj le const mul
-- statement:
--   The T construction uses the norm Inf isometry Conj le const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormInfIsometryConjLeConstMulStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormInfIsometryConjLeConstMulStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormInfIsometryConjLeConstMul
import Mathlib
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormInfIsometryConjLeConstMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.normInf_isometryConj_le_const_mul : ∀ (D : D7) (V V' : HSp D) (I : GlobalTheory.Mem.Isom.IsoMat V V') (θ : InfF D), IsInfFam θ → ∃ C : ℝ, 0 ≤ C ∧ ∀ g : GA D V, normInf θ V' (I.kap g) ≤ C * normInf θ V g := by sorry
