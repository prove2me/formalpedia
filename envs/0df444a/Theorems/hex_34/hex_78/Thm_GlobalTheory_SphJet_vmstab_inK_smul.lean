-- Prove2me | Theorems.hex_34.hex_78.Thm_GlobalTheory_SphJet_vmstab_inK_smul
-- name    : GlobalTheory.SphJet.vmstab_inK_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:06:17.520207+00:00
-- url     : https://prove2.me/theorems/3478d27d-dba5-5186-8bbf-5de6d82553b7
-- title:
--   Sph Jet: vmstab in K smul
-- statement:
--   The Sph Jet construction uses the vmstab in K smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerKTypesPTensorStableUnderK.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerKTypesPTensorStableUnderK.lean#L36-L43

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
import Definitions.hex_b8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerKTypesPTensorStableUnderK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet
variable {n : ℕ}

theorem GlobalTheory.SphJet.vmstab_inK_smul {ε : Fin n → Bool} {Y : Matrix (Fin n) (Fin n) ℂ} (h : Formalism.REAL.inK ε Y) (t : ℝ) :
    Formalism.REAL.inK ε ((t : ℂ) • Y) := by sorry
