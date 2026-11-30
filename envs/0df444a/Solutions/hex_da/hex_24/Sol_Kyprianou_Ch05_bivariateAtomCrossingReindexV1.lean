-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateAtomCrossingReindexV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:02:26.999142+00:00
-- url     : https://prove2.me/submissions/a492dcaa-bc86-462f-9aad-e15ed871d515

import Theorems.hex_a3.hex_4a.Thm_Kyprianou_Ch05_uniqueCrossingReindexENNRealV1
import Theorems.hex_4c.hex_a8.Thm_Kyprianou_Ch05_monotoneMarkedCrossingClockUniqueV1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {I : Type} (active : I → Prop) (s : I → ℝ) (z : I → ℝ × ℝ)
    (f g : NNReal → ℝ) (hm : Monotone g)
    (hinj : ∀ i j, active i → active j → s i = s j → i = j)
    (hmark : ∀ i, active i → 0 < s i →
      f (s i).toNNReal - Function.leftLim f (s i).toNNReal = (z i).1 ∧
      g (s i).toNNReal - Function.leftLim g (s i).toNNReal = (z i).2)
    (hex : ∀ t : NNReal, 0 < t → 0 < g t-Function.leftLim g t →
      ∃ i, active i ∧ s i = (t : ℝ))
    (η x : ℝ) (T S B A : Set ℝ) (hBp : B ⊆ Icc (0 : ℝ) x) :
    (∑' i : I, if active i then
      (if 0 < s i ∧ (z i).1 ∈ T ∧ Function.leftLim f (s i).toNNReal ∈ S ∧
        x-Function.leftLim g (s i).toNNReal ∈ B ∧
        Function.leftLim g (s i).toNNReal+(z i).2-x ∈ A ∧
        Function.leftLim g (s i).toNNReal ≤ x ∧
        x < Function.leftLim g (s i).toNNReal+(z i).2
      then ENNReal.ofReal (Real.exp (-η*s i)) else 0) else 0) =
    ∑' t : NNReal, if 0 < t ∧ g t > x ∧ Function.leftLim g t ∈ Icc (0 : ℝ) x ∧
      g t-x ∈ A ∧ x-Function.leftLim g t ∈ B ∧
      f t-Function.leftLim f t ∈ T ∧ Function.leftLim f t ∈ S
    then ENNReal.ofReal (Real.exp (-η*(t : ℝ))) else 0 := by
  classical
  let c (i : I) := (s i).toNNReal
  let L := Function.leftLim g
  let M := Function.leftLim f
  let E (i : I) := 0 < s i ∧ (z i).1 ∈ T ∧ M (c i) ∈ S ∧
    x-L (c i) ∈ B ∧ L (c i)+(z i).2-x ∈ A ∧ L (c i) ≤ x ∧ x < L (c i)+(z i).2
  let C (i : I) := active i ∧ E i
  let D (t : NNReal) := 0 < t ∧ g t > x ∧ L t ∈ Icc (0 : ℝ) x ∧
    g t-x ∈ A ∧ x-L t ∈ B ∧ f t-M t ∈ T ∧ M t ∈ S
  let w (t : NNReal) := ENNReal.ofReal (Real.exp (-η*(t : ℝ)))
  have hmap (i : I) (hi : C i) : D (c i) := by
    obtain ⟨hact,ht,hT,hS,hB,hA,hL,hG⟩ := hi
    obtain ⟨hf,hg⟩ := hmark i hact ht
    change f (c i)-M (c i) = _ at hf
    change g (c i)-L (c i) = _ at hg
    have hb := hBp hB
    refine ⟨Real.toNNReal_pos.mpr ht,by linarith,⟨by linarith [hb.2],hL⟩,?_,hB,?_,hS⟩
    · rwa [show g (c i)-x = L (c i)+(z i).2-x by linarith]
    · rwa [hf]
  have hci (i j : I) (hi : C i) (hj : C j) (hh : c i = c j) : i = j := by
    have h := congrArg (fun t : NNReal => (t : ℝ)) hh
    simp only [c,Real.coe_toNNReal _ hi.2.1.le,Real.coe_toNNReal _ hj.2.1.le] at h
    exact hinj i j hi.1 hj.1 h
  have huniq (t u : NNReal) (ht : D t) (hu : D u) : t = u :=
    ENNReal.coe_injective ((monotoneMarkedCrossingClockUniqueV1 g hm x t ht.1 ht.2.1 ht.2.2.1.2).symm.trans
      (monotoneMarkedCrossingClockUniqueV1 g hm x u hu.1 hu.2.1 hu.2.2.1.2))
  have hsurj (t : NNReal) (ht : D t) : ∃ i, C i ∧ c i = t := by
    obtain ⟨ht0,hG,hL,hA,hB,hT,hS⟩ := ht
    obtain ⟨i,ha,hs⟩ := hex t ht0 (by linarith [hL.2])
    have hp : 0 < s i := by rw [hs]; exact_mod_cast ht0
    have hc : c i = t := by simp [c,hs]
    obtain ⟨hf,hg⟩ := hmark i ha hp
    change f (c i)-M (c i) = _ at hf
    change g (c i)-L (c i) = _ at hg
    rw [hc] at hf hg
    refine ⟨i,⟨ha,hp,?_,?_,?_,?_,?_,?_⟩,hc⟩
    · rwa [← hf]
    · rwa [hc]
    · rwa [hc]
    · rw [hc,← hg,show L t+(g t-L t)-x = g t-x by ring]; exact hA
    · rw [hc]; exact hL.2
    · rw [hc,← hg]; linarith
  have he := uniqueCrossingReindexENNRealV1 c C D w hmap hci huniq hsurj
  calc
    _ = ∑' i, @ite ENNReal (C i) (Classical.propDecidable (C i)) (w (c i)) 0 := by
      apply tsum_congr
      intro i
      by_cases hi : active i
      · by_cases hj : E i
        · rw [if_pos hi,if_pos (show E i from hj),if_pos (show C i from ⟨hi,hj⟩)]
          simp [w,c,Real.coe_toNNReal _ hj.1.le]
        · rw [if_pos hi,if_neg (show ¬ E i from hj),if_neg (show ¬ C i from fun h => hj h.2)]
      · rw [if_neg hi,if_neg (show ¬ C i from fun h => hi h.1)]
    _ = ∑' t, @ite ENNReal (D t) (Classical.propDecidable (D t)) (w t) 0 := he
    _ = _ := by
      apply tsum_congr
      intro t
      split_ifs <;> rfl
