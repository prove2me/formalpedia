-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.anti_avoid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:06:22.853127+00:00
-- url     : https://prove2.me/submissions/ae9b2dd9-7443-4149-9e67-3c1d96d74b77

import Mathlib
import Definitions.hex_f4.hex_8c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGDiff
import Definitions.hex_a9.hex_11.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGTheta
import Theorems.hex_ad.hex_40.Thm_PositivityTheory_UnitarySelfGeneration_anti_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution {B : Type} [CommRing B] (σ : B ≃+* B) (hσ : ∀ x, σ (σ x) = x) (I : Ideal B)
    (hI : ∀ x ∈ I, σ x ∈ I) (hspan : Ideal.span (Set.range fun x : B => x - σ x) = ⊤)
    (S : Finset (Ideal B)) (hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ I ≤ P * I) :
    ∃ x ∈ I, ∀ P ∈ S, x - σ x ∉ P * I := by
  classical
  have hmap : ∀ P : Ideal B, P * I ≤ (P.comap σ * I).comap σ := by
    intro P
    rw [Ideal.mul_le]
    intro r hr s hs
    rw [Ideal.mem_comap, map_mul]
    refine Ideal.mul_mem_mul ?_ (hI s hs)
    rw [Ideal.mem_comap, hσ]
    exact hr
  have hneg : ∀ x : B, σ (x - σ x) = -(x - σ x) := by
    intro x
    rw [map_sub, hσ, neg_sub]
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro _
    exact ⟨0, I.zero_mem, fun P hP => by simp at hP⟩
  intro P S hPS ih hS
  obtain ⟨x, hxI, hx⟩ := ih (fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ))
  obtain ⟨hPmax, hPI⟩ := hS P (Finset.mem_insert_self P S)
  by_cases hxP : x - σ x ∈ P * I
  swap
  · refine ⟨x, hxI, fun Q hQ => ?_⟩
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact hxP
    · exact hx Q hQ
  by_cases hσP : P.comap σ ∈ S
  · exfalso
    apply hx _ hσP
    have h1 := Ideal.mem_comap.mp (hmap P hxP)
    rw [hneg] at h1
    exact neg_mem_iff.mp h1
  have hPc : (P.comap σ).IsPrime := Ideal.comap_isPrime σ P
  have hnot : ¬ ((S.inf fun Q => Q ⊓ Q.comap σ : Ideal B) : Set B) ⊆
      (P : Set B) ∪ (P.comap σ : Set B) := by
    rw [Ideal.subset_union]
    rintro (hle | hle)
    · obtain ⟨Q, hQ, hQle⟩ := (Ideal.IsPrime.inf_le' hPmax.isPrime).mp hle
      have hQmax := (hS Q (Finset.mem_insert_of_mem hQ)).1
      rcases hPmax.isPrime.inf_le.mp hQle with h | h
      · exact hPS (by rw [← hQmax.eq_of_le hPmax.ne_top h]; exact hQ)
      · apply hσP
        have hQle' : Q ≤ P.comap σ := fun q hq => by
          rw [Ideal.mem_comap]
          apply h
          rw [Ideal.mem_comap, hσ]
          exact hq
        rw [← hQmax.eq_of_le hPc.ne_top hQle']
        exact hQ
    · obtain ⟨Q, hQ, hQle⟩ := (Ideal.IsPrime.inf_le' hPc).mp hle
      have hQmax := (hS Q (Finset.mem_insert_of_mem hQ)).1
      rcases hPc.inf_le.mp hQle with h | h
      · exact hσP (by rw [← hQmax.eq_of_le hPc.ne_top h]; exact hQ)
      · apply hPS
        have hQle' : Q ≤ P := fun q hq => by
          have h2 := h (show σ q ∈ Q.comap σ by rw [Ideal.mem_comap, hσ]; exact hq)
          rw [Ideal.mem_comap, hσ] at h2
          exact h2
        rw [← hQmax.eq_of_le hPmax.ne_top hQle']
        exact hQ
  obtain ⟨a, haK, haP⟩ := Set.not_subset.mp hnot
  rw [Set.mem_union, not_or] at haP
  obtain ⟨haP1, haP2⟩ := haP
  have hσa : σ a ∉ P := fun h => haP2 (Ideal.mem_comap.mpr h)
  have haQ : ∀ Q ∈ S, a ∈ Q := by
    intro Q hQ
    have h := Finset.inf_le (f := fun Q : Ideal B => Q ⊓ Q.comap σ) hQ haK
    exact (Submodule.mem_inf.mp h).1
  have hc : σ (a * σ a) = a * σ a := by
    rw [map_mul, hσ, mul_comm]
  have hcP : a * σ a ∉ P := fun h => (hPmax.isPrime.mem_or_mem h).elim haP1 hσa
  obtain ⟨y, hyI, hy⟩ := PositivityTheory.UnitarySelfGeneration.anti_one σ I hspan P hPI
  have hyD : y - σ y ∈ I := I.sub_mem hyI (hI y hyI)
  refine ⟨x + a * σ a * y, I.add_mem hxI (I.mul_mem_left _ hyI), fun Q hQ => ?_⟩
  have hD : x + a * σ a * y - σ (x + a * σ a * y) = (x - σ x) + a * σ a * (y - σ y) := by
    rw [map_add, map_mul, hc]
    ring
  rw [hD]
  rcases Finset.mem_insert.mp hQ with rfl | hQ
  · intro hmem
    apply hy
    rw [Submodule.add_mem_iff_right _ hxP] at hmem
    obtain ⟨d, e, he, hde⟩ := hPmax.exists_inv hcP
    have hyz : y - σ y = d * (a * σ a * (y - σ y)) + e * (y - σ y) := by
      calc y - σ y = (d * (a * σ a) + e) * (y - σ y) := by rw [hde, one_mul]
        _ = d * (a * σ a * (y - σ y)) + e * (y - σ y) := by ring
    rw [hyz]
    exact add_mem (Ideal.mul_mem_left _ d hmem) (Ideal.mul_mem_mul he hyD)
  · intro hmem
    apply hx Q hQ
    have hcQ : a * σ a * (y - σ y) ∈ Q * I :=
      Ideal.mul_mem_mul (Ideal.mul_mem_right _ Q (haQ Q hQ)) hyD
    exact (Submodule.add_mem_iff_left _ hcQ).mp hmem
end PositivityTheory.UnitarySelfGeneration
