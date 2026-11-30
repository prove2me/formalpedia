-- Prove2me | Theorems.hex_37.hex_2f.Thm_P2M_GlobalTheory_SnMass_VolN_herm_smul_right__83f74ce50fd4
-- name    : P2M_GlobalTheory_SnMass_VolN_herm_smul_right__83f74ce50fd4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:09:56.868567+00:00
-- url     : https://prove2.me/theorems/372fc892-8677-5b3b-9b47-565548b9be49
-- title:
--   P2 M Global Theory Sn Mass Vol N herm smul right  83f74ce50fd4: P2 M Global Theory Sn Mass Vol N herm smul right  83f74ce50fd4
-- statement:
--   The P2 M Global Theory Sn Mass Vol N herm smul right  83f74ce50fd4 construction uses the P2 M Global Theory Sn Mass Vol N herm smul right  83f74ce50fd4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L161-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L161-L163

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
variable {E : Type} [Field E] {n : ℕ}
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped TensorProduct ENNReal nonZeroDivisors
variable {E : Type} [Field E] {n : ℕ}

theorem P2M_GlobalTheory_SnMass_VolN_herm_smul_right__83f74ce50fd4 (H : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (x y : Fin n → ℂ) :
    _root_.Formalism.QuantumDeterminants.herm H x (c • y) = star c * _root_.Formalism.QuantumDeterminants.herm H x y := by sorry

alias «GlobalTheory».«SnMass».«VolN».«herm_smul_right'» := P2M_GlobalTheory_SnMass_VolN_herm_smul_right__83f74ce50fd4
