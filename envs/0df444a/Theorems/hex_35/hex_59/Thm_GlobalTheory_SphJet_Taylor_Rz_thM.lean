-- Prove2me | Theorems.hex_35.hex_59.Thm_GlobalTheory_SphJet_Taylor_Rz_thM
-- name    : GlobalTheory.SphJet.Taylor.Rz_thM
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:05:43.033596+00:00
-- url     : https://prove2.me/theorems/35595518-3fa9-5d42-a646-e4627dc694d3
-- title:
--   Taylor: Rz th M
-- statement:
--   The Taylor construction uses the Rz th M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IteratedDerivInnerExpEqWordJetForms.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IteratedDerivInnerExpEqWordJetForms.lean#L56-L59

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_18.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedDerivInnerExpEqWordJetForms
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
open GlobalTheory GlobalTheory.SphJet GlobalTheory.SphJet.Taylor
variable {n : ℕ}

theorem GlobalTheory.SphJet.Taylor.Rz_thM {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (ε : Fin n → Bool)
    (X : Matrix (Fin n) (Fin n) ℂ) (g : Matrix (Fin n) (Fin n) ℂ → B) (z : Matrix (Fin n) (Fin n) ℂ) :
    Rz (thM ε X) g z = ∑ p : Fin n × Fin n, X p.1 p.2 • Rz (thE ε p) g z := by sorry
