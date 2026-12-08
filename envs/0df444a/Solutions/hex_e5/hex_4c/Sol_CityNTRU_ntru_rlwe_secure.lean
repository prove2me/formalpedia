-- Prove2me | solution 1 for CityNTRU.ntru_rlwe_secure
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:58.3971+00:00
-- url     : https://prove2.me/submissions/63bb0d8a-4212-425f-bb84-f5f9dd747f84

import Mathlib
import Definitions.hex_d6.hex_3c.Def_CityNTRU

namespace CityNTRUSol
open CityNTRU

theorem prob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (Nat.card {ω // E ω} : ℝ) / (Nat.card Ω : ℝ) := by
  classical
  unfold prob
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem prob_congr {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω → Prop)
    (E' : Ω' → Prop) (h : ∀ ω, E ω ↔ E' (e ω)) : prob E = prob E' := by
  rw [prob_eq, prob_eq, Nat.card_congr (e.subtypeEquiv h), Nat.card_congr e]

theorem prob_not {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    prob (fun ω => ¬ E ω) = 1 - prob E := by
  classical
  rw [prob_eq, prob_eq]
  have h : Nat.card {ω // E ω} + Nat.card {ω // ¬ E ω} = Nat.card Ω := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl E)]
  have hpos : (0 : ℝ) < (Nat.card Ω : ℝ) := by exact_mod_cast Nat.card_pos
  have h' : (Nat.card {ω // E ω} : ℝ) + (Nat.card {ω // ¬ E ω} : ℝ) = (Nat.card Ω : ℝ) := by
    exact_mod_cast h
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, h', div_self hpos.ne']

theorem sec {R : Type} [CommRing R] [Fintype R] {M : Type}
    (p : R) (hp : IsUnit p) (emb : M → R) (K : KeySampler R) (χ : Sampler R)
    (A : CPAAdv R M) :
    advCPA p emb K χ A ≤
      2 * advNTRU K (ntruRed p emb χ A) + 2 * advRLWE χ (rlweRed p emb A) := by
  obtain ⟨u, rfl⟩ := hp
  have e1 : prob (fun w : (ntruRed (↑u) emb χ A).Ω × K.Ω =>
      (ntruRed (↑u) emb χ A).guess w.1 (K.g w.2 * ((K.f w.2)⁻¹ : Rˣ)) = true)
      = prob (cpaWin (↑u) emb K χ A) := by
    refine prob_congr ⟨fun w => (w.1.1, w.1.2.1, w.2, w.1.2.2.1, w.1.2.2.2),
      fun w => ((w.1, w.2.1, w.2.2.2.1, w.2.2.2.2), w.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
      (fun w => ?_)
    simp [ntruRed, cpaWin, KeySampler.pk]
  have e2 : prob (fun w : (ntruRed (↑u) emb χ A).Ω × R =>
      (ntruRed (↑u) emb χ A).guess w.1 w.2 = true)
      = prob (fun w : (rlweRed (↑u) emb A).Ω × R × χ.Ω × χ.Ω =>
        (rlweRed (↑u) emb A).guess w.1
          (w.2.1, w.2.1 * χ.draw w.2.2.1 + χ.draw w.2.2.2) = true) := by
    refine prob_congr ⟨fun w => ((w.1.1, w.1.2.1), w.2, w.1.2.2.1, w.1.2.2.2),
      fun w => ((w.1.1, w.1.2, w.2.2.1, w.2.2.2), w.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
      (fun w => ?_)
    obtain ⟨⟨ω, b, s, e⟩, a⟩ := w
    have h : (↑u : R) * a * χ.draw s + ↑u * χ.draw e = ↑u * (a * χ.draw s + χ.draw e) := by ring
    simp [ntruRed, rlweRed, h]
  have e3 : prob (fun w : (rlweRed (↑u) emb A).Ω × R × R =>
      (rlweRed (↑u) emb A).guess w.1 (w.2.1, w.2.2) = true) = 1 / 2 := by
    have a : prob (fun w : (rlweRed (↑u) emb A).Ω × R × R =>
        (rlweRed (↑u) emb A).guess w.1 (w.2.1, w.2.2) = true)
        = prob (fun w : (A.Ω × Bool) × R × R => A.guess w.1.1 (↑u * w.2.1) w.2.2 = w.1.2) := by
      refine prob_congr ⟨fun w => (w.1, w.2.1,
          ↑u * w.2.2 + emb (sel w.1.2 (A.choose w.1.1 (↑u * w.2.1)))),
        fun w => (w.1, w.2.1,
          ↑u⁻¹ * (w.2.2 - emb (sel w.1.2 (A.choose w.1.1 (↑u * w.2.1))))),
        fun w => Prod.ext rfl (Prod.ext rfl (by simp)),
        fun w => Prod.ext rfl (Prod.ext rfl (by simp))⟩ _ _ (fun w => ?_)
      simp only [rlweRed, decide_eq_true_eq]
      exact Iff.rfl
    have b : prob (fun w : (A.Ω × Bool) × R × R => A.guess w.1.1 (↑u * w.2.1) w.2.2 = w.1.2)
        = prob (fun w : (A.Ω × Bool) × R × R =>
          ¬ (A.guess w.1.1 (↑u * w.2.1) w.2.2 = w.1.2)) := by
      refine prob_congr ⟨fun w => ((w.1.1, !w.1.2), w.2), fun w => ((w.1.1, !w.1.2), w.2),
        fun w => by simp, fun w => by simp⟩ _ _ (fun w => ?_)
      obtain ⟨⟨ω, b⟩, a, y⟩ := w
      cases b <;> cases A.guess ω (↑u * a) y <;> simp
    have c := prob_not (fun w : (A.Ω × Bool) × R × R =>
      A.guess w.1.1 (↑u * w.2.1) w.2.2 = w.1.2)
    rw [a]
    linarith
  unfold advCPA advNTRU advRLWE
  rw [e1, e2, e3]
  generalize prob (cpaWin (↑u) emb K χ A) = P0
  generalize prob (fun w : (rlweRed (↑u) emb A).Ω × R × χ.Ω × χ.Ω =>
        (rlweRed (↑u) emb A).guess w.1
          (w.2.1, w.2.1 * χ.draw w.2.2.1 + χ.draw w.2.2.2) = true) = P1
  rcases abs_cases (2 * P0 - 1) with h1 | h1 <;> rcases abs_cases (P0 - P1) with h2 | h2 <;>
    rcases abs_cases (P1 - 1 / 2) with h3 | h3 <;> linarith [h1.1, h2.1, h3.1]

end CityNTRUSol

open CityNTRU in
/-- **IND-CPA security from decisional NTRU and Ring-LWE (cf. SS11,
computational form over an abstract ring).** Let `R` be a finite commutative ring and `p` a unit of `R`. For every
key sampler `K`, error sampler `χ`, message embedding `emb` and IND-CPA adversary `A` against
`pk = p·g/f`, `ct = pk·s + p·e + emb(m)`,
`Adv^cpa(A) ≤ 2·Adv^ntru(ntruRed A) + 2·Adv^rlwe(rlweRed A)`,
with the fixed reductions `ntruRed` and `rlweRed`. -/
theorem solution {R : Type} [CommRing R] [Fintype R] {M : Type}
    (p : R) (hp : IsUnit p) (emb : M → R) (K : KeySampler R) (χ : Sampler R)
    (A : CPAAdv R M) :
    advCPA p emb K χ A ≤
      2 * advNTRU K (ntruRed p emb χ A) + 2 * advRLWE χ (rlweRed p emb A) := by
  exact CityNTRUSol.sec p hp emb K χ A
