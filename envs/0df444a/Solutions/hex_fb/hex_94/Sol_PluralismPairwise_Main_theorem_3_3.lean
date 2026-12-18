-- Prove2me | solution 1 for PluralismPairwise.Main.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:13:57.256017+00:00
-- url     : https://prove2.me/submissions/2404673c-5874-4414-84d2-ebdd94c2ba46

import Theorems.hex_67.hex_39.Thm_PluralismPairwise_Main_lemma_2_2
import Theorems.hex_e0.hex_33.Thm_PluralismPairwise_Main_lemma_B_3

open PluralismPairwise.Main

theorem solution {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*} [∀ x, Fintype (Y x)]
    {I : Type*} [Fintype I] [DecidableEq I]
    (phi : RuleAggregator (Rule X Y)) (hperm : PermutationInvariant phi)
    (M : PriorityModel I (Rule X Y)) (hmodel : IsPriorityModel M) (hnorm : IsNormalized M)
    (J : Finset I) (hJ : J.Nonempty)
    (hinsep : ∀ j ∈ J, PerfectlyInseparablePriority M j)
    (hremain : 0 < remainingWeight M (↑J : Set I)) (h : LinkFunction) :
    ScaleFreeIndistinguishable h phi M (removePriorities M (↑J : Set I)) := by
  classical
  set W := remainingWeight M (↑J : Set I) with hW
  set M' := removePriorities M (↑J : Set I) with hM'
  -- net directional evidence of one priority
  let c : Query X Y → I → ℝ := fun q i =>
    PluralismPairwise.Main.posPart (phi (fun F => gap M i F q)) -
      PluralismPairwise.Main.posPart (phi (fun F => gap M i F q.swap))
  have hdec : ∀ q, decisiveness phi M q = ∑ i, M.weight i * c q i := by
    intro q
    simp only [decisiveness, directionalMinus, directionalPlus, c, mul_sub,
      Finset.sum_sub_distrib]
  have hdec' : ∀ q, decisiveness phi M' q =
      ∑ i : {i // i ∉ (↑J : Set I)}, M'.weight i * c q i.1 := by
    intro q
    simp only [decisiveness, directionalMinus, directionalPlus, c, mul_sub,
      Finset.sum_sub_distrib]
    rfl
  -- perfectly inseparable priorities contribute nothing (Lemma B.3)
  have hcJ : ∀ q, ∀ i ∈ J, c q i = 0 := by
    intro q i hi
    by_cases hq : q.y = q.y'
    · have : q.swap = q := by
        cases q with
        | mk x y y' => simp only [Query.swap] at hq ⊢; rw [hq]
      simp only [c, this, sub_self]
    · have := lemma_B_3 phi hperm M hmodel hnorm i q (hinsep i hi q hq)
      simp only [c, this, sub_self]
  have hsumW : ∑ i : {i // i ∉ (↑J : Set I)}, M.weight i.1 = W := by
    rw [hW, remainingWeight]
    exact (Finset.sum_subtype _ (fun x => by simp) _).symm
  have key : ∀ q, decisiveness phi M q = W * decisiveness phi M' q := by
    intro q
    rw [hdec, hdec', Finset.mul_sum]
    have h1 : ∀ i : {i // i ∉ (↑J : Set I)},
        W * (M'.weight i * c q i.1) = M.weight i.1 * c q i.1 := by
      intro i
      simp only [hM', removePriorities]
      rw [← hW]
      field_simp
    simp only [h1]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i => i ∉ (↑J : Set I)))
      (fun x => by simp) (fun i => M.weight i * c q i), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ J
    · simp [hi, hcJ q i hi]
    · simp [hi]
  have hmodel' : IsPriorityModel M' := by
    refine ⟨fun i => div_nonneg (hmodel.1 i.1) hremain.le, ?_⟩
    simp only [hM', removePriorities]
    rw [← hW, ← Finset.sum_div, hsumW, div_self hremain.ne']
  have hnorm' : IsNormalized M' := fun i F F' => hnorm i.1 F F'
  have hresp : ∀ b b', 0 < b → 0 < b' → b * W = b' → ∀ q,
      zeroResponse h b phi M q = zeroResponse h b' phi M' q := by
    intro b b' hb hb' hbb q
    rw [(lemma_2_2 h b hb phi M hmodel hnorm q).2.2.2.2,
      (lemma_2_2 h b' hb' phi M' hmodel' hnorm' q).2.2.2.2]
    have e : b * decisiveness phi M q = b' * decisiveness phi M' q := by
      rw [key, ← hbb]; ring
    funext r
    cases r
    · simp only [scaledLink, e]
    · simp only [scaledLink, mul_neg, e]
    · rfl
    · rfl
  refine ⟨fun b hb => ⟨b * W, by positivity, hresp b (b * W) hb (by positivity) rfl⟩,
    fun b' hb' => ⟨b' / W, by positivity, hresp (b' / W) b' (by positivity) hb' ?_⟩⟩
  field_simp
