-- Prove2me | Theorems.hex_03.hex_00.Thm_P2M_GlobalTheory_T_exists_eq_const_mul_prod_inner_of_slotwise__b59caf6e3361
-- name    : P2M_GlobalTheory_T_exists_eq_const_mul_prod_inner_of_slotwise__b59caf6e3361
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:11:48.376973+00:00
-- url     : https://prove2.me/theorems/03004759-459e-5fd2-948d-db5c117ad965
-- title:
--   P2 M Global Theory T exists eq const mul prod inner of slotwise  b59caf6e3361: P2 M Global Theory T exists eq const mul prod inner of slotwise  b59caf6e3361
-- statement:
--   The P2 M Global Theory T exists eq const mul prod inner of slotwise  b59caf6e3361 construction uses the P2 M Global Theory T exists eq const mul prod inner of slotwise  b59caf6e3361 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEqConstMulProdInnerOfSlotwiseStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEqConstMulProdInnerOfSlotwiseStatement.lean#L11-L12

import Mathlib
import Definitions.hex_0b.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqConstMulProdInnerOfSlotwise
import Mathlib
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Definitions.hex_df.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqConstMulProdInnerOfSlotwiseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix Filter
open scoped TensorProduct ContDiff InnerProductSpace Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_eq_const_mul_prod_inner_of_slotwise__b59caf6e3361 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Hs : ι → Type) [∀ i, NormedAddCommGroup (Hs i)] [∀ i, InnerProductSpace ℂ (Hs i)] (B : (∀ i, Hs i) → (∀ i, Hs i) → ℂ), (∀ i v v', ∃ c : ℂ, ∀ w w' : Hs i, B (Function.update v i w) (Function.update v' i w') = c * ⟪w, w'⟫_ℂ) → ∃ c : ℂ, ∀ v v', B v v' = c * ∏ i, ⟪v i, v' i⟫_ℂ := by sorry

alias «GlobalTheory».«T».«exists_eq_const_mul_prod_inner_of_slotwise'» := P2M_GlobalTheory_T_exists_eq_const_mul_prod_inner_of_slotwise__b59caf6e3361
