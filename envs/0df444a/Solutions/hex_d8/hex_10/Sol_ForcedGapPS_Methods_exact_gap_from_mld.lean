-- Prove2me | solution 1 for ForcedGapPS.Methods.exact_gap_from_mld
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:22:10.240085+00:00
-- url     : https://prove2.me/submissions/447b6d8e-aeef-44b9-82ef-73c3ea2edbbf

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem

open Matrix

open ForcedGapPS.Methods in
theorem eg_key {M N K : ℕ} (D : DecodingProblem M N K) (i : Fin K)
    (σ : Fin M → ZMod 2) (b : ZMod 2) (e : Fin N → ZMod 2) :
    (D.modified i).H *ᵥ e = appendBit σ b ↔ D.H *ᵥ e = σ ∧ (D.A *ᵥ e) i = b := by
  have key : (D.modified i).H *ᵥ e = appendBit (D.H *ᵥ e) ((D.A *ᵥ e) i) := by
    funext r
    refine Fin.lastCases ?_ (fun r => ?_) r <;>
      simp [DecodingProblem.modified, appendBit, Matrix.mulVec, Matrix.of_apply]
  rw [key]
  constructor
  · intro h
    refine ⟨funext fun r => ?_, ?_⟩
    · have := congrFun h r.castSucc; simpa [appendBit] using this
    · have := congrFun h (Fin.last M); simpa [appendBit] using this
  · rintro ⟨h1, h2⟩; rw [h1, h2]

open ForcedGapPS.Methods in
theorem eg_mm {M N K : ℕ} (D : DecodingProblem M N K) (σ : Fin M → ZMod 2)
    (lstar : Fin K → ZMod 2) (hstar : D.IsMostLikelyClass σ lstar) (i : Fin K) :
    (D.modified i).mldValue (appendBit σ (1 - lstar i)) = D.compValue σ lstar i ∧
      ∀ e : Fin N → ZMod 2,
        (D.modified i).H *ᵥ e = appendBit σ (1 - lstar i) →
        (D.modified i).IsMostLikelyClass (appendBit σ (1 - lstar i)) (D.A *ᵥ e) →
          (D.A *ᵥ e) i ≠ lstar i ∧ D.classProb σ (D.A *ᵥ e) = D.compValue σ lstar i := by
  have z2 : ∀ x y : ZMod 2, x ≠ y ↔ x = 1 - y := by decide
  set b := 1 - lstar i with hb
  have hcp : ∀ mu, (D.modified i).classProb (appendBit σ b) mu =
      if mu i = b then D.classProb σ mu else 0 := by
    intro mu
    unfold DecodingProblem.classProb
    split_ifs with hmu
    · refine Finset.sum_congr rfl fun e _ => ?_
      have hp : (D.modified i).prob e = D.prob e := rfl
      have hA : (D.modified i).A = D.A := rfl
      rw [hp, hA]
      congr 1
      apply propext
      rw [eg_key]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3, hmu]⟩, h3⟩
    · refine Finset.sum_eq_zero fun e _ => ?_
      rw [if_neg]
      rintro ⟨h1, h3⟩
      rw [eg_key] at h1
      have hA : (D.modified i).A = D.A := rfl
      rw [hA] at h3
      exact hmu (by rw [← h3]; exact h1.2)
  have hprob : ∀ e, 0 ≤ D.prob e := by
    intro e; unfold DecodingProblem.prob
    refine Finset.prod_nonneg fun j _ => mul_nonneg (pow_nonneg ?_ _) (pow_nonneg (D.p_nonneg j) _)
    linarith [D.p_lt_half j]
  have hcnn : ∀ mu, 0 ≤ D.classProb σ mu := by
    intro mu; unfold DecodingProblem.classProb
    exact Finset.sum_nonneg fun e _ => by split_ifs <;> simp [hprob]
  have hflip : Function.update lstar i (lstar i + 1) i ≠ lstar i := by
    rw [Function.update_self]; intro h
    have : (1 : ZMod 2) = 0 := by linear_combination h
    exact absurd this (by decide)
  haveI : Nonempty {mu : Fin K → ZMod 2 // mu i ≠ lstar i} := ⟨⟨_, hflip⟩⟩
  have hb2 : BddAbove (Set.range fun mu : {mu : Fin K → ZMod 2 // mu i ≠ lstar i} =>
      D.classProb σ mu) := (Set.finite_range _).bddAbove
  have hcomp_nn : 0 ≤ D.compValue σ lstar i :=
    (hcnn _).trans (le_ciSup hb2 ⟨_, hflip⟩)
  have hle_comp : ∀ mu, mu i ≠ lstar i → D.classProb σ mu ≤ D.compValue σ lstar i :=
    fun mu h => le_ciSup hb2 ⟨mu, h⟩
  have hb1 : BddAbove (Set.range fun mu : Fin K → ZMod 2 =>
      (D.modified i).classProb (appendBit σ b) mu) := (Set.finite_range _).bddAbove
  refine ⟨?_, ?_⟩
  · unfold DecodingProblem.mldValue
    apply le_antisymm
    · refine ciSup_le fun mu => ?_
      rw [hcp]
      split_ifs with hmu
      · exact hle_comp mu ((z2 _ _).2 hmu)
      · exact hcomp_nn
    · unfold DecodingProblem.compValue
      refine ciSup_le fun mu => ?_
      have := le_ciSup hb1 mu.1
      rw [hcp, if_pos ((z2 _ _).1 mu.2)] at this
      exact this
  · intro e he hmost
    have hAi : (D.A *ᵥ e) i = b := ((eg_key D i σ b e).1 he).2
    have hne : (D.A *ᵥ e) i ≠ lstar i := (z2 _ _).2 hAi
    refine ⟨hne, le_antisymm (hle_comp _ hne) ?_⟩
    unfold DecodingProblem.compValue
    refine ciSup_le fun mu => ?_
    have := hmost mu.1
    rw [hcp, hcp, if_pos ((z2 _ _).1 mu.2), if_pos hAi] at this
    exact this

open ForcedGapPS.Methods in
theorem eg_cp {M N K : ℕ} (D : DecodingProblem M N K) (σ : Fin M → ZMod 2)
    (lstar : Fin K → ZMod 2) (i : Fin K) (mu : Fin K → ZMod 2) :
    (D.modified i).classProb (appendBit σ (1 - lstar i)) mu =
      if mu i ≠ lstar i then D.classProb σ mu else 0 := by
  have z2 : ∀ x y : ZMod 2, x ≠ y ↔ x = 1 - y := by decide
  unfold DecodingProblem.classProb
  split_ifs with hmu
  · rw [z2] at hmu
    refine Finset.sum_congr rfl fun e _ => ?_
    have hp : (D.modified i).prob e = D.prob e := rfl
    have hA : (D.modified i).A = D.A := rfl
    rw [hp, hA]
    congr 1
    apply propext
    rw [eg_key]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3, hmu]⟩, h3⟩
  · refine Finset.sum_eq_zero fun e _ => ?_
    rw [if_neg]
    rintro ⟨h1, h3⟩
    rw [eg_key] at h1
    have hA : (D.modified i).A = D.A := rfl
    rw [hA] at h3
    exact hmu (by rw [← h3, z2]; exact h1.2)

open ForcedGapPS.Methods in
theorem eg_sc {M N K : ℕ} (hK : 0 < K) (D : DecodingProblem M N K)
    (σ : Fin M → ZMod 2) (lstar : Fin K → ZMod 2) (hstar : D.IsMostLikelyClass σ lstar) :
    (∀ lam : Fin K → ZMod 2, lam ≠ lstar → ∃ i, lam i ≠ lstar i) ∧
      D.secondValue σ lstar = ⨆ i : Fin K, D.compValue σ lstar i := by
  have p1 : ∀ lam : Fin K → ZMod 2, lam ≠ lstar → ∃ i, lam i ≠ lstar i := by
    intro lam h; by_contra hc; push_neg at hc; exact h (funext hc)
  refine ⟨p1, ?_⟩
  have hflip : ∀ i : Fin K, Function.update lstar i (lstar i + 1) i ≠ lstar i := by
    intro i; rw [Function.update_self]; intro h
    have : (1 : ZMod 2) = 0 := by linear_combination h
    exact absurd this (by decide)
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hne2 : ∀ i, Nonempty {mu : Fin K → ZMod 2 // mu i ≠ lstar i} :=
    fun i => ⟨⟨_, hflip i⟩⟩
  haveI : Nonempty {mu : Fin K → ZMod 2 // mu ≠ lstar} :=
    ⟨⟨Function.update lstar ⟨0, hK⟩ (lstar ⟨0, hK⟩ + 1), fun h => hflip ⟨0, hK⟩ (by rw [h])⟩⟩
  have hb1 : BddAbove (Set.range fun mu : {mu : Fin K → ZMod 2 // mu ≠ lstar} => D.classProb σ mu) :=
    (Set.finite_range _).bddAbove
  have hb2 : ∀ i, BddAbove (Set.range fun mu : {mu : Fin K → ZMod 2 // mu i ≠ lstar i} =>
      D.classProb σ mu) := fun i => (Set.finite_range _).bddAbove
  have hb3 : BddAbove (Set.range fun i : Fin K => D.compValue σ lstar i) :=
    (Set.finite_range _).bddAbove
  apply le_antisymm
  · unfold DecodingProblem.secondValue
    refine ciSup_le fun mu => ?_
    obtain ⟨i, hi⟩ := p1 mu.1 mu.2
    refine le_trans ?_ (le_ciSup hb3 i)
    unfold DecodingProblem.compValue
    exact le_ciSup (hb2 i) ⟨mu.1, hi⟩
  · refine ciSup_le fun i => ?_
    haveI := hne2 i
    unfold DecodingProblem.compValue
    refine ciSup_le fun mu => ?_
    unfold DecodingProblem.secondValue
    exact le_ciSup hb1 ⟨mu.1, fun h => mu.2 (by rw [h])⟩

open ForcedGapPS.Methods in
theorem solution {M N K : ℕ} (hK : 0 < K) (D : DecodingProblem M N K)
    (σ : Fin M → ZMod 2) (lstar : Fin K → ZMod 2) (hstar : D.IsMostLikelyClass σ lstar) :
    (∀ i : Fin K,
      (∀ lam : Fin K → ZMod 2,
        (D.modified i).classProb (appendBit σ (1 - lstar i)) lam =
          if lam i ≠ lstar i then D.classProb σ lam else 0) ∧
      (D.modified i).mldValue (appendBit σ (1 - lstar i)) = D.compValue σ lstar i ∧
      (∀ (lhat : Fin K → ZMod 2) (e : Fin N → ZMod 2),
        (D.modified i).IsMostLikelyClass (appendBit σ (1 - lstar i)) lhat →
        (D.modified i).H *ᵥ e = appendBit σ (1 - lstar i) → D.A *ᵥ e = lhat →
          lhat i ≠ lstar i ∧ D.classProb σ lhat = D.compValue σ lstar i)) ∧
    D.secondValue σ lstar = (⨆ i : Fin K, D.compValue σ lstar i) ∧
    D.exactGap σ lstar =
      DecodingProblem.elog (D.mldValue σ) -
        DecodingProblem.elog
          (⨆ i : Fin K, (D.modified i).mldValue (appendBit σ (1 - lstar i))) := by
  have hsec := (eg_sc hK D σ lstar hstar).2
  have hmld : D.mldValue σ = D.classProb σ lstar := by
    unfold DecodingProblem.mldValue
    apply le_antisymm
    · exact ciSup_le hstar
    · exact le_ciSup (Set.finite_range _).bddAbove lstar
  refine ⟨fun i => ⟨eg_cp D σ lstar i, (eg_mm D σ lstar hstar i).1, ?_⟩, hsec, ?_⟩
  · intro lhat e hl he hAe
    subst hAe
    exact (eg_mm D σ lstar hstar i).2 e he hl
  · unfold DecodingProblem.exactGap
    rw [hmld, hsec]
    congr 2
    exact iSup_congr fun i => ((eg_mm D σ lstar hstar i).1).symm
