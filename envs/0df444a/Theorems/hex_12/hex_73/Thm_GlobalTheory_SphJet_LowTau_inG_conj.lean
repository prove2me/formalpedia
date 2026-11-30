-- Prove2me | Theorems.hex_12.hex_73.Thm_GlobalTheory_SphJet_LowTau_inG_conj
-- name    : GlobalTheory.SphJet.LowTau.inG_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:05:48.909759+00:00
-- url     : https://prove2.me/theorems/12730863-d6de-5e6c-bf5a-6b721c2c2974
-- title:
--   Low Tau: in G conj
-- statement:
--   The Low Tau construction uses the in G conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHolomorphicLowestKTypeComplexified.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHolomorphicLowestKTypeComplexified.lean#L17-L26

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_7e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KTypeExtendsHolomorphicComplexifiedK
import Definitions.hex_c3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHolomorphicLowestKTypeComplexified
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
open GlobalTheory GlobalTheory.SphJet GlobalTheory.SphJet.LowTau

theorem GlobalTheory.SphJet.LowTau.inG_conj {n : ℕ} {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} (h : inG ε X) :
    inG ε (X.map star) := by sorry
