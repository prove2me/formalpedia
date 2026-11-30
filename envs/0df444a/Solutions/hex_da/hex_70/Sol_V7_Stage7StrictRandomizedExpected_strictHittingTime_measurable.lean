-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.strictHittingTime_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:58.74378+00:00
-- url     : https://prove2.me/submissions/9996c734-2dac-4b7c-ba23-468c59a01fca

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
import Theorems.hex_1f.hex_26.Thm_V7_Stage7StrictRandomizedExpected_strictHittingTime_eq_iInf
import Theorems.hex_7d.hex_6e.Thm_V7_Stage7StrictRandomizedExpected_hardSuccessEvent_measurable


set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (eps H : ℝ) (heps : ∀ ω, (method ω).eps = eps) :
    Measurable (fun ω => strictHittingTime (method ω) (hardOracle eps x0 H)
      (fun N => causalTrace method x0 (hardOracle eps x0 H) N ω)) := by
  classical
  let success : ℕ → Set Ω := fun N => {ω |
    StrictSuccessThrough (method ω) (hardOracle eps x0 H)
      (causalTrace method x0 (hardOracle eps x0 H) N ω) N}
  have hsuccess : ∀ N, MeasurableSet (success N) :=
    fun N => hardSuccessEvent_measurable method x0 eps H heps N
  have hvalue : ∀ N, Measurable (fun ω =>
      if ω ∈ success N then (N : ENNReal) else ⊤) := fun N =>
    measurable_const.ite (hsuccess N) measurable_const
  have hinf : Measurable (fun ω => ⨅ N : ℕ,
      if ω ∈ success N then (N : ENNReal) else ⊤) :=
    Measurable.iInf hvalue
  convert hinf using 1
  funext ω
  rw [strictHittingTime_eq_iInf]
  rfl
end V7.Stage7StrictRandomizedExpected
