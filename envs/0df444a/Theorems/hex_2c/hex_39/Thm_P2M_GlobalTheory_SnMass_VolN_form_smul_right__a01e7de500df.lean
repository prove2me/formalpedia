-- Prove2me | Theorems.hex_2c.hex_39.Thm_P2M_GlobalTheory_SnMass_VolN_form_smul_right__a01e7de500df
-- name    : P2M_GlobalTheory_SnMass_VolN_form_smul_right__a01e7de500df
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:09:53.712449+00:00
-- url     : https://prove2.me/theorems/2c39c9f4-8f39-53bb-89ec-1858f4f55160
-- title:
--   P2 M Global Theory Sn Mass Vol N form smul right  a01e7de500df: P2 M Global Theory Sn Mass Vol N form smul right  a01e7de500df
-- statement:
--   The P2 M Global Theory Sn Mass Vol N form smul right  a01e7de500df construction uses the P2 M Global Theory Sn Mass Vol N form smul right  a01e7de500df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L28-L31

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped TensorProduct ENNReal nonZeroDivisors
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)

theorem P2M_GlobalTheory_SnMass_VolN_form_smul_right__a01e7de500df (c : E) (x y : Fin n → E) :
    _root_.GlobalTheory.SgAlg.form σ J x (c • y) = σ c * _root_.GlobalTheory.SgAlg.form σ J x y := by sorry

alias «GlobalTheory».«SnMass».«VolN».«form_smul_right'» := P2M_GlobalTheory_SnMass_VolN_form_smul_right__a01e7de500df
