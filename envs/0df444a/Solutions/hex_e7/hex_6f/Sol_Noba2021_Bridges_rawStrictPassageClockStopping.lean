-- Prove2me | solution 1 for Noba2021.Bridges.rawStrictPassageClockStopping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:14:06.56272+00:00
-- url     : https://prove2.me/submissions/d6489497-130a-44bd-ae72-2f394bea95b2

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_59.hex_7e.Thm_Noba2021_Bridges_rationalStrictCrossing
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (a : ℝ) :
    ∃ G : (ℝ≥0 → ℝ) → WithTop ℝ≥0, Measurable G ∧
      (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
        (X : ℝ≥0 → Ω → ℝ), Adapted F X → IsStoppingTime F (fun ω => G (fun t => X t ω))) ∧
      ∀ p : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        G p=firstAbove (fun t (_ : Unit) => p t) a () := by
  let G (p : ℝ≥0 → ℝ) : ℝ≥0∞ :=
    ⨅ r : ℚ, if 0 < Real.toNNReal (r:ℝ) ∧ a<p (Real.toNNReal (r:ℝ))
      then (Real.toNNReal (r:ℝ):ℝ≥0∞) else ⊤
  have hG : Measurable G := Measurable.iInf (fun r => Measurable.ite
    ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (measurable_pi_apply _)))
      measurable_const measurable_const)
  refine ⟨G,hG,?_,?_⟩
  · intro Ω mΩ F hF X hX
    refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous (f:=F) (τ:=fun ω => G (fun t => X t ω)) ?_
    intro t
    let B (r : ℚ) := if 0<Real.toNNReal (r:ℝ) ∧ Real.toNNReal (r:ℝ)<t
      then {ω | a<X (Real.toNNReal (r:ℝ)) ω} else ∅
    have hB (r : ℚ) : MeasurableSet[F t] (B r) := by
      unfold B
      split_ifs with h
      · exact F.mono h.2.le _ (measurableSet_lt measurable_const (hX _))
      · exact @MeasurableSet.empty Ω (F t)
    have hE : {ω | G (fun u => X u ω)<(t:WithTop ℝ≥0)}=⋃ r : ℚ,B r := by
      ext ω
      change G (fun u => X u ω)<(t:ℝ≥0∞) ↔ _
      unfold G
      rw [iInf_lt_iff,mem_iUnion]
      constructor
      · rintro ⟨r,hr⟩
        split_ifs at hr with he
        · exact ⟨r,by simpa only [B,if_pos (And.intro he.1 (WithTop.coe_lt_coe.mp hr)),mem_setOf_eq] using he.2⟩
        · exact (not_lt_of_ge le_top hr).elim
      · rintro ⟨r,hr⟩
        unfold B at hr
        split_ifs at hr with he
        · change a<X (Real.toNNReal (r:ℝ)) ω at hr
          exact ⟨r,by rw [if_pos (And.intro he.1 hr)]; exact WithTop.coe_lt_coe.mpr he.2⟩
        · exact hr.elim
    exact hE.symm ▸ MeasurableSet.iUnion hB
  · intro p hP
    change G p=(firstAbove (fun t (_ : Unit) => p t) a () : ℝ≥0∞)
    apply eq_of_forall_gt_iff
    intro w
    change G p<(w:ℝ≥0∞) ↔ _
    unfold G
    rw [iInf_lt_iff]
    refine Iff.trans ?_ (Noba2021.Bridges.rationalStrictCrossing p a (w:WithTop ℝ≥0) hP).symm
    constructor
    · rintro ⟨r,hr⟩
      split_ifs at hr with h
      · exact ⟨r,h.1,hr,h.2⟩
      · exact (not_lt_of_ge le_top hr).elim
    · rintro ⟨r,hr,hrw,hb⟩
      exact ⟨r,by rwa [if_pos (show 0<Real.toNNReal (r:ℝ) ∧ a<p (Real.toNNReal (r:ℝ)) from ⟨hr,hb⟩)]⟩
