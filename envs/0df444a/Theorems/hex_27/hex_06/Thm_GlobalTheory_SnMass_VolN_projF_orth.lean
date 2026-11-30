-- Prove2me | Theorems.hex_27.hex_06.Thm_GlobalTheory_SnMass_VolN_projF_orth
-- name    : GlobalTheory.SnMass.VolN.projF_orth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:16:19.801328+00:00
-- url     : https://prove2.me/theorems/270605bc-58a1-492e-895e-972c92cd92b0
-- title:
--   Vol N: proj F orth
-- statement:
--   The Vol N construction uses the proj F orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L85-L96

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

theorem GlobalTheory.SnMass.VolN.projF_orth {r : ℕ} (e g : Fin r → Fin n → E)
    (hee : ∀ c d, _root_.GlobalTheory.SgAlg.form σ J (e c) (e d) = 0)
    (hgg : ∀ c d, _root_.GlobalTheory.SgAlg.form σ J (g c) (g d) = 0)
    (hge : ∀ c d, _root_.GlobalTheory.SgAlg.form σ J (g c) (e d) = if c = d then 1 else 0)
    (heg : ∀ c d, _root_.GlobalTheory.SgAlg.form σ J (e c) (g d) = if c = d then 1 else 0)
    (u : Fin n → E) (b : Fin r) :
    _root_.GlobalTheory.SgAlg.form σ J (_root_.GlobalTheory.SnMass.VolN.projF σ J e g u) (e b) = 0 ∧
      _root_.GlobalTheory.SgAlg.form σ J (_root_.GlobalTheory.SnMass.VolN.projF σ J e g u) (g b) = 0 := by sorry
