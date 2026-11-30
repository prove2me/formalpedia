-- Prove2me | solution 1 for GlobalTheory.JointHarm.fnShape_of_jointShape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:14:44.938002+00:00
-- url     : https://prove2.me/submissions/27dafce9-4ccd-461e-b7d3-08e21f1d1630

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
import Theorems.hex_f3.hex_44.Thm_GlobalTheory_JointHarm_ListShape_posFn_eq_zero
import Theorems.hex_fb.hex_31.Thm_GlobalTheory_JointHarm_ListShape_negFn_eq_zero
import Theorems.hex_8d.hex_6a.Thm_GlobalTheory_JointHarm_ListShape_posFn_antitone
import Theorems.hex_b4.hex_ff.Thm_GlobalTheory_JointHarm_ListShape_negFn_antitone
import Theorems.hex_f1.hex_9a.Thm_GlobalTheory_JointHarm_ListShape_disj
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_JointHarm_ListShape_pad_getD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm
open ListShape
namespace GlobalTheory.JointHarm
theorem _root_.solution (p q r s : ℕ) (μ : Ix p q → ℚ) (μ' : Ix r s → ℚ)
    (h : JointShape p q r s μ μ') : FnShape p q r s μ μ' := by
  obtain ⟨a, b, c, d, ha, hc, hb, hd, ha', hb', hc', hd', hab, hcd, had, hcb, hμ, hμ'⟩ := h
  refine ⟨posFn a, negFn b, posFn c, negFn d, posFn_antitone ha', negFn_antitone hb',
    posFn_antitone hc', negFn_antitone hd', fun i hi => posFn_eq_zero (by omega),
    fun i hi => negFn_eq_zero (by omega), fun i hi => posFn_eq_zero (by omega),
    fun i hi => negFn_eq_zero (by omega), disj hab, disj hcd, disj had, disj hcb,
    fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hμ]
    exact pad_getD ha hb hab i
  · rw [hμ]
    exact pad_getD hc hd hcd i
  · rw [hμ']
    exact pad_getD ha hd had i
  · rw [hμ']
    exact pad_getD hc hb hcb i
end GlobalTheory.JointHarm
