-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousClockFactorOnCompact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:54:42.961129+00:00
-- url     : https://prove2.me/submissions/ef3fb85e-8b45-44e0-a084-b2b014244b07

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Function Topology
open scoped NNReal
set_option autoImplicit false

/-- Continuous monotone occupation descends continuously to the clock's
level interval when it is constant on every clock plateau. -/
theorem solution (L A : NNReal → NNReal)
    (hLc : Continuous L) (hLm : Monotone L)
    (hAc : Continuous A) (hAm : Monotone A)
    (hplateau : ∀ s t, L s = L t → A s = A t) (T : NNReal) :
    let D := Icc (0 : NNReal) T
    let E := Icc (L 0) (L T)
    let f : D → E := fun t => ⟨L t, hLm t.2.1, hLm t.2.2⟩
    ∃ G : E → NNReal, Continuous G ∧ Monotone G ∧
      ∀ t : D, G (f t) = A t := by
  classical
  dsimp only
  let D := Icc (0 : NNReal) T
  let E := Icc (L 0) (L T)
  let f : D → E := fun t => ⟨L t, hLm t.2.1, hLm t.2.2⟩
  letI : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  have hf : Continuous f :=
    (hLc.comp continuous_subtype_val).subtype_mk _
  have hs : Surjective f := by
    intro r
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (zero_le : (0 : NNReal) ≤ T)
      hLc.continuousOn r.2
    exact ⟨⟨t,ht⟩,Subtype.ext he⟩
  let q : E → D := fun r => Classical.choose (hs r)
  have hq (r : E) : f (q r) = r := Classical.choose_spec (hs r)
  let G : E → NNReal := fun r => A (q r)
  have he (t : D) : G (f t) = A t := by
    apply hplateau
    exact congrArg Subtype.val (hq (f t))
  have hG : Continuous G := by
    apply (hf.isClosedMap.isQuotientMap hf hs).continuous_iff.mpr
    have hEq : G ∘ f = fun t : D => A t := funext he
    rw [hEq]
    exact hAc.comp continuous_subtype_val
  refine ⟨G,hG,?_,he⟩
  intro r s hrs
  rcases lt_or_eq_of_le hrs with hlt | rfl
  · apply hAm
    by_contra! hn
    have h := hLm hn.le
    change (f (q s) : NNReal) ≤ (f (q r) : NNReal) at h
    rw [hq s,hq r] at h
    exact (not_le_of_gt hlt) h
  · exact le_rfl
