-- Prove2me | solution 1 for LateralTheory.DivDb.ConjugateIdempotents.IdemConj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:57:03.897954+00:00
-- url     : https://prove2.me/submissions/dc3ed6b9-e089-4705-ad12-8106b1f63e52

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_05.hex_77.Def_Development_EtaleCohomology_DivisorCycles_ConjugateIdempotents
import Theorems.hex_33.hex_69.Thm_LateralTheory_DivDb_ConjugateIdempotents_right_p
import Theorems.hex_33.hex_4e.Thm_LateralTheory_DivDb_ConjugateIdempotents_left_q
import Theorems.hex_b6.hex_2e.Thm_LateralTheory_DivDb_ConjugateIdempotents_key
import Theorems.hex_08.hex_10.Thm_LateralTheory_DivDb_ConjugateIdempotents_compose
import Theorems.hex_58.hex_90.Thm_LateralTheory_DivDb_ConjugateIdempotents_count

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ConjugateIdempotents
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.ConjugateIdempotents
theorem _root_.solution : IdemConj := by
  intro C _ _ N n A p q hp hpc hq hqc hA
  classical
  obtain ⟨Q, hQd⟩ : ∃ Q : Fin n → Finset (Fin n), ∀ j k, j ∈ Q k ↔ Iso A (q j) (p k) :=
    ⟨fun k => Finset.univ.filter (fun j => Iso A (q j) (p k)), by simp⟩
  have hF1 : ∀ j k, ¬ Iso A (q j) (p k) → q j * p k = 0 := fun j k h => by
    by_contra h'
    exact h (key A p q hp hpc hq hqc hA j k 1 A.one_mem (by rwa [mul_one]))
  have hQ : ∀ j k k', j ∈ Q k → j ∈ Q k' → Q k = Q k' := by
    intro j k k' h1 h2
    rw [hQd] at h1 h2
    ext j'
    rw [hQd, hQd]
    exact ⟨fun h3 => compose hp hq h1 h2 h3, fun h3 => compose hp hq h2 h1 h3⟩
  have hne : ∀ k, (Q k).Nonempty := by
    intro k
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hp.2 k
    rw [← one_mul (p k), ← hq.1.complete, Finset.sum_mul]
    refine Finset.sum_eq_zero (fun j _ => hF1 j k (fun hR => ?_))
    have := (hQd j k).2 hR
    rw [h] at this
    exact Finset.notMem_empty _ this
  have hcard := count A p q hp hq Q hQd hF1 hQ hne
  obtain ⟨L, hL⟩ : ∃ L : Finset (Fin n) → Finset (Fin n), ∀ S k, k ∈ L S ↔ Q k = S ∧ k ∉ S :=
    ⟨fun S => Finset.univ.filter (fun k => Q k = S ∧ k ∉ S), by simp⟩
  obtain ⟨M, hM⟩ : ∃ M : Finset (Fin n) → Finset (Fin n), ∀ S j, j ∈ M S ↔ j ∈ S ∧ Q j ≠ S :=
    ⟨fun S => Finset.univ.filter (fun j => j ∈ S ∧ Q j ≠ S), by simp⟩
  have hLM : ∀ k0, (L (Q k0)).card = (M (Q k0)).card := by
    intro k0
    have e1 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun k => Q k = Q k0)) (fun k => k ∈ Q k0)
    have e2 := Finset.card_filter_add_card_filter_not (s := Q k0) (fun j => Q j = Q k0)
    rw [hcard k0] at e1
    have e3 : (Finset.univ.filter (fun k => Q k = Q k0)).filter (fun k => k ∈ Q k0) =
        (Q k0).filter (fun j => Q j = Q k0) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have e4 : (Finset.univ.filter (fun k => Q k = Q k0)).filter (fun k => ¬ k ∈ Q k0) = L (Q k0) := by
      ext x; simp only [hL, Finset.mem_filter, Finset.mem_univ, true_and]
    have e5 : (Q k0).filter (fun j => ¬ Q j = Q k0) = M (Q k0) := by
      ext x; simp only [hM, Finset.mem_filter]
    rw [e3, e4] at e1
    rw [e5] at e2
    omega
  let g : Finset (Fin n) → Fin n → Fin n := fun S k =>
    if h : (L S).card = (M S).card ∧ k ∈ L S then ((L S).equivOfCardEq h.1 ⟨k, h.2⟩ : Fin n) else k
  have hg : ∀ S k (h : (L S).card = (M S).card ∧ k ∈ L S),
      g S k = ((L S).equivOfCardEq h.1 ⟨k, h.2⟩ : Fin n) := fun S k h => by
    simp only [g, dif_pos h]
  let f : Fin n → Fin n := fun k => if k ∈ Q k then k else g (Q k) k
  have hkL : ∀ k, k ∉ Q k → (L (Q k)).card = (M (Q k)).card ∧ k ∈ L (Q k) :=
    fun k hk => ⟨hLM k, (hL _ _).2 ⟨rfl, hk⟩⟩
  have hfM : ∀ k, k ∉ Q k → f k ∈ Q k ∧ Q (f k) ≠ Q k := by
    intro k hk
    have e : f k = g (Q k) k := by simp only [f, if_neg hk]
    rw [e, hg _ _ (hkL k hk), ← hM]
    exact ((L (Q k)).equivOfCardEq (hkL k hk).1 ⟨k, (hkL k hk).2⟩).2
  have hfQ : ∀ k, f k ∈ Q k := by
    intro k
    by_cases hk : k ∈ Q k
    · simp only [f, if_pos hk]; exact hk
    · exact (hfM k hk).1
  have hfix : ∀ k, k ∈ Q k → f k = k := fun k hk => by simp only [f, if_pos hk]
  have hinj : Function.Injective f := by
    intro k k' hkk
    by_cases hk : k ∈ Q k <;> by_cases hk' : k' ∈ Q k'
    · rwa [hfix k hk, hfix k' hk'] at hkk
    · exfalso
      have hm := hfM k' hk'
      rw [← hkk, hfix k hk] at hm
      exact hm.2 (hQ k k k' hk hm.1)
    · exfalso
      have hm := hfM k hk
      rw [hkk, hfix k' hk'] at hm
      exact hm.2 (hQ k' k' k hk' hm.1)
    · have hQQ : Q k = Q k' := hQ (f k) k k' (hfQ k) (by rw [hkk]; exact hfQ k')
      have e1 : f k = g (Q k) k := by simp only [f, if_neg hk]
      have e2 : f k' = g (Q k) k' := by simp only [f, if_neg hk']; rw [hQQ]
      have hk'L : (L (Q k)).card = (M (Q k)).card ∧ k' ∈ L (Q k) :=
        ⟨hLM k, (hL _ _).2 ⟨hQQ.symm, by rw [hQQ]; exact hk'⟩⟩
      rw [e1, e2, hg _ _ (hkL k hk), hg _ _ hk'L] at hkk
      have := ((L (Q k)).equivOfCardEq (hkL k hk).1).injective (Subtype.ext hkk)
      exact congrArg Subtype.val this
  let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hR : ∀ j, Iso A (q (f j)) (p j) := fun j => (hQd _ _).1 (hfQ j)
  unfold Iso at hR
  choose α hαA β hβA hab hba hqa hpb using hR
  have hαp : ∀ j, α j * p j = α j := fun j => right_p (hp.1.idem j) (hqa j)
  have hqα : ∀ j, q (f j) * α j = α j := fun j => left_q (hq.1.idem _) (hqa j)
  have hpβ : ∀ j, p j * β j = β j := fun j => left_q (hp.1.idem j) (hpb j)
  have hβq : ∀ j, β j * q (f j) = β j := fun j => right_p (hq.1.idem _) (hpb j)
  have hvw : (∑ j, α j) * ∑ j, β j = 1 := by
    rw [Finset.sum_mul_sum]
    calc ∑ i, ∑ j, α i * β j = ∑ i, q (π i) := Finset.sum_congr rfl (fun i _ => by
            rw [Finset.sum_eq_single i]
            · exact hab i
            · intro j _ hji
              rw [← hαp i, ← hpβ j, mul_assoc, ← mul_assoc (p i), hp.1.ortho (Ne.symm hji), zero_mul,
                mul_zero]
            · simp)
      _ = ∑ i, q i := Equiv.sum_comp π q
      _ = 1 := hq.1.complete
  have hwv : (∑ j, β j) * ∑ j, α j = 1 := by
    rw [Finset.sum_mul_sum]
    calc ∑ i, ∑ j, β i * α j = ∑ i, p i := Finset.sum_congr rfl (fun i _ => by
            rw [Finset.sum_eq_single i]
            · exact hba i
            · intro j _ hji
              rw [← hβq i, ← hqα j, mul_assoc, ← mul_assoc (q (f i)),
                hq.1.ortho (hinj.ne (Ne.symm hji)), zero_mul, mul_zero]
            · simp)
      _ = 1 := hp.1.complete
  refine ⟨∑ j, α j, A.sum_mem (fun j _ => hαA j), ⟨⟨_, _, hvw, hwv⟩, rfl⟩, π, ?_, ?_⟩
  · intro j
    have h1 : (∑ k, α k) * p j = α j := by
      rw [Finset.sum_mul, Finset.sum_eq_single j]
      · exact hαp j
      · intro k _ hkj
        rw [← hαp k, mul_assoc, hp.1.ortho hkj, mul_zero]
      · simp
    have h2 : q (f j) * ∑ k, α k = α j := by
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · exact hqα j
      · intro k _ hkj
        rw [← hqα k, ← mul_assoc, hq.1.ortho (hinj.ne (Ne.symm hkj)), zero_mul]
      · simp
    show (∑ k, α k) * p j = q (f j) * ∑ k, α k
    rw [h1, h2]
  · rintro i ⟨a, ha, h⟩
    show f i = i
    exact hfix i ((hQd i i).2 (key A p q hp hpc hq hqc hA i i a ha h))
end LateralTheory.DivDb.ConjugateIdempotents
