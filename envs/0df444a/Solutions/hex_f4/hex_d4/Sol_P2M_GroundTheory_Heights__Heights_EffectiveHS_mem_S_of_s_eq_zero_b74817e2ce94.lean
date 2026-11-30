-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_mem_S_of_s_eq_zero_b74817e2ce94
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:05:41.103449+00:00
-- url     : https://prove2.me/submissions/7264ef7d-620a-42a1-b2d5-9abfeca815a4

import Mathlib
import Definitions.hex_2c.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionNearS
import Definitions.hex_bb.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOne
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_ea.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution {X : EmbDatum 1} (Z : ZeroDatum X) {j : Fin X.A.n} {x : X.U}
    (hx : x ∈ (X.A.chart j).source) (h0 : Z.s 0 j x = 0) : x ∈ Z.S := by
  show ∀ i, Z.s i (chartIdx X.A x) x = 0
  intro i
  rw [Subsingleton.elim i 0]
  have hc : x ∈ (X.A.chart (chartIdx X.A x)).source := Classical.choose_spec (X.A.cover x)
  have hmem : Z.s 0 ∈ X.L.sections 1 := by
    show lin X.e (Z.c 0) ∈ X.L.sections 1
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (X.e_mem k)
  have key := hmem.2.1 j (chartIdx X.A x) x ⟨hx, hc⟩
  rw [h0, pow_one] at key
  exact (mul_eq_zero.mp key.symm).resolve_left (X.L.ne_zero _ _ x ⟨hx, hc⟩)
end GroundTheory.Heights₂.Heights.EffectiveHS
