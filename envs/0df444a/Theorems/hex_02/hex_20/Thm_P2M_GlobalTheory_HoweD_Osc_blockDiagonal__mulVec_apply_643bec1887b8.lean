-- Prove2me | Theorems.hex_02.hex_20.Thm_P2M_GlobalTheory_HoweD_Osc_blockDiagonal__mulVec_apply_643bec1887b8
-- name    : P2M_GlobalTheory_HoweD_Osc_blockDiagonal__mulVec_apply_643bec1887b8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:08.203603+00:00
-- url     : https://prove2.me/theorems/0220d6c1-63de-52c1-8aa1-058ab9261e7f
-- title:
--   P2 M Global Theory Howe D Osc block Diagonal  mul Vec apply 643bec1887b8: P2 M Global Theory Howe D Osc block Diagonal  mul Vec apply 643bec1887b8
-- statement:
--   The P2 M Global Theory Howe D Osc block Diagonal  mul Vec apply 643bec1887b8 construction uses the P2 M Global Theory Howe D Osc block Diagonal  mul Vec apply 643bec1887b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOscillatorActionNormalisingSchrodinger.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOscillatorActionNormalisingSchrodinger.lean#L22-L30

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_65.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOsc
import Definitions.hex_9a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionNormalisingSchrodingerOper
import Definitions.hex_39.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionNormalisingSchrodinger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil Matrix
noncomputable section
open GlobalTheory GlobalTheory.HoweD GlobalTheory.HoweD.Osc
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ι → ℕ}

theorem P2M_GlobalTheory_HoweD_Osc_blockDiagonal__mulVec_apply_643bec1887b8 {m : (Σ w : ι, Ix (P w) (Q w)) → Type} [∀ o, Fintype (m o)]
    [∀ o, DecidableEq (m o)] (M : ∀ o, Matrix (m o) (m o) ℂ) (v : (Σ o, m o) → ℂ) (o : Σ w : ι, Ix (P w) (Q w))
    (b : m o) : (blockDiagonal' M *ᵥ v) ⟨o, b⟩ = ∑ b', M o b b' * v ⟨o, b'⟩ := by sorry

alias «GlobalTheory».«HoweD».«Osc».«blockDiagonal'_mulVec_apply» := P2M_GlobalTheory_HoweD_Osc_blockDiagonal__mulVec_apply_643bec1887b8
