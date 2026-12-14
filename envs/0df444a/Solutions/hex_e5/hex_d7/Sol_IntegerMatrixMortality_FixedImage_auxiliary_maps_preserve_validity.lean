-- Prove2me | solution 1 for IntegerMatrixMortality.FixedImage.auxiliary_maps_preserve_validity
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:05:18.351467+00:00
-- url     : https://prove2.me/submissions/c2093376-ee04-4210-a265-ca345c670d4d

import Definitions.hex_fb.hex_9e.Def_IntegerMatrixMortality_FixedImage_ScanInterfaces

set_option autoImplicit false

open IntegerMatrixMortality.FixedImage

namespace IntegerMatrixMortality.FixedImage.P2M_e5d70694

lemma bijOn_pair {α : Type*} (S : Set α) (f g : α → α) (hf : Set.MapsTo f S S)
    (hg : Set.MapsTo g S S) (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) :
    Set.BijOn f S S ∧ Set.BijOn f Sᶜ Sᶜ := by
  refine ⟨Set.InvOn.bijOn ⟨fun x _ => hgf x, fun x _ => hfg x⟩ hf hg,
    Set.InvOn.bijOn ⟨fun x _ => hgf x, fun x _ => hfg x⟩ ?_ ?_⟩
  · intro x hx hfx
    exact hx (hgf x ▸ hg hfx)
  · intro x hx hgx
    exact hx (hfg x ▸ hf hgx)

lemma valid_some (p : ℕ) (x : ℚ) : Valid p (some x) ↔ ¬ (p : ℤ) ∣ (x.den : ℤ) := Iff.rfl

lemma tr_some (c : ℤ) (x : ℚ) : translate c (some x) = some (x + c) := by
  simp [translate, projectiveAction, rationalMatrix, translationMatrix]

lemma tr_none (c : ℤ) : translate c none = none := by
  simp [translate, projectiveAction, rationalMatrix, translationMatrix]

lemma tr_inv (c : ℤ) (z : ProjectivePoint) : translate (-c) (translate c z) = z := by
  cases z with
  | none => simp [tr_none]
  | some x => simp [tr_some]

lemma tr_maps (p : ℕ) (c : ℤ) : Set.MapsTo (translate c) {z | Valid p z} {z | Valid p z} := by
  intro z hz
  cases z with
  | none => exact hz.elim
  | some x =>
    simp only [Set.mem_ofPred_eq, tr_some, valid_some, Rat.add_intCast_den] at hz ⊢
    exact hz

def sg (neg : Bool) : ℤ := if neg then -1 else 1

lemma sg_mul_self (neg : Bool) : sg neg * sg neg = 1 := by cases neg <;> simp [sg]

lemma aux_some (p : ℕ) (neg : Bool) (h : ℤ) (x : ℚ) :
    auxiliary p neg h (some x) =
      if (p : ℚ) * h * x + 1 = 0 then none
      else some ((sg neg : ℚ) * x / ((p : ℚ) * h * x + 1)) := by
  cases neg <;> simp [sg, auxiliary, projectiveAction, rationalMatrix, auxiliaryMatrix]

lemma aux_none (p : ℕ) (neg : Bool) (h : ℤ) :
    auxiliary p neg h none =
      if (p : ℚ) * h = 0 then none else some ((sg neg : ℚ) / ((p : ℚ) * h)) := by
  cases neg <;> simp [sg, auxiliary, projectiveAction, rationalMatrix, auxiliaryMatrix]

lemma key_rat (p : ℕ) (h s : ℤ) (x : ℚ) (hV : (p : ℤ) * h * x.num + x.den ≠ 0) :
    (p : ℚ) * h * x + 1 ≠ 0 ∧
      (s : ℚ) * x / ((p : ℚ) * h * x + 1) =
        ((s * x.num : ℤ) : ℚ) / (((p : ℤ) * h * x.num + x.den : ℤ) : ℚ) := by
  have hn : x * x.den = x.num := Rat.mul_den_eq_num x
  have h1 : ((p : ℚ) * h * x + 1) * x.den = (((p : ℤ) * h * x.num + x.den : ℤ) : ℚ) := by
    push_cast
    rw [← hn]
    ring
  have hV' : (((p : ℤ) * h * x.num + x.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hV
  have hD0 : (p : ℚ) * h * x + 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact hV' h1.symm
  refine ⟨hD0, ?_⟩
  rw [div_eq_div_iff hD0 hV', ← h1]
  push_cast
  rw [← hn]
  ring

lemma den_not_dvd (p : ℕ) (u v : ℤ) (hv : ¬ (p : ℤ) ∣ v) :
    ¬ (p : ℤ) ∣ ((((u : ℚ) / (v : ℚ)).den : ℕ) : ℤ) := by
  intro hd
  apply hv
  refine dvd_trans hd ?_
  rw [← Rat.divInt_eq_div]
  exact Rat.den_dvd u v

lemma res_div (p : ℕ) (hp : p.Prime) (u v E : ℤ) (hv : ¬ (p : ℤ) ∣ v)
    (hu : (p : ℤ) ∣ u - E * v) :
    (p : ℤ) ∣ ((u : ℚ) / (v : ℚ)).num - E * ((((u : ℚ) / (v : ℚ)).den : ℕ) : ℤ) := by
  set y := (u : ℚ) / (v : ℚ) with hy
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv (dvd_zero _)
  have hv0' : (v : ℚ) ≠ 0 := by exact_mod_cast hv0
  have key : y.num * v = u * (y.den : ℤ) := by
    have h1 : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    have h2 : y * v = u := by
      rw [hy]
      field_simp
    have : (y.num : ℚ) * v = u * (y.den : ℚ) := by
      rw [h1, ← h2]
      ring
    exact_mod_cast this
  have h3 : (y.num - E * y.den) * v = (u - E * v) * y.den := by linear_combination key
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (p : ℤ) ∣ (y.num - E * y.den) * v := by
    rw [h3]
    exact dvd_mul_of_dvd_left hu _
  rcases hpr.dvd_or_dvd this with h | h
  · exact h
  · exact absurd h hv

lemma not_dvd_V (p : ℕ) (h : ℤ) (x : ℚ) (hz : ¬ (p : ℤ) ∣ (x.den : ℤ)) :
    ¬ (p : ℤ) ∣ ((p : ℤ) * h * x.num + x.den) := by
  intro hdv
  apply hz
  have : (p : ℤ) ∣ (p : ℤ) * h * x.num := ⟨h * x.num, by ring⟩
  exact (dvd_add_right this).mp hdv

lemma ne_zero_of_not_dvd (p : ℕ) (v : ℤ) (hv : ¬ (p : ℤ) ∣ v) : v ≠ 0 := by
  rintro rfl
  exact hv (dvd_zero _)

lemma aux_maps (p : ℕ) (neg : Bool) (h : ℤ) :
    Set.MapsTo (auxiliary p neg h) {z | Valid p z} {z | Valid p z} := by
  intro z hz
  cases z with
  | none => exact hz.elim
  | some x =>
    have hz' : ¬ (p : ℤ) ∣ (x.den : ℤ) := hz
    have hV := not_dvd_V p h x hz'
    obtain ⟨hD0, hval⟩ := key_rat p h (sg neg) x (ne_zero_of_not_dvd p _ hV)
    show Valid p (auxiliary p neg h (some x))
    rw [aux_some, if_neg hD0, hval]
    exact den_not_dvd p _ _ hV

lemma aux_res (p : ℕ) (hp : p.Prime) (neg : Bool) (h : ℤ) (z : ProjectivePoint) (e : ℤ)
    (hz : HasResidue p z e) : HasResidue p (auxiliary p neg h z) (sg neg * e) := by
  obtain ⟨x, rfl, hval, hres⟩ := hz
  have hz' : ¬ (p : ℤ) ∣ (x.den : ℤ) := hval
  have hV := not_dvd_V p h x hz'
  obtain ⟨hD0, hv⟩ := key_rat p h (sg neg) x (ne_zero_of_not_dvd p _ hV)
  refine ⟨((sg neg * x.num : ℤ) : ℚ) / (((p : ℤ) * h * x.num + x.den : ℤ) : ℚ), ?_, ?_, ?_⟩
  · rw [aux_some, if_neg hD0, hv]
  · exact aux_maps p neg h hval
  · apply res_div p hp _ _ _ hV
    have : sg neg * x.num - sg neg * e * ((p : ℤ) * h * x.num + x.den) =
        sg neg * (x.num - e * x.den) - (p : ℤ) * (sg neg * e * h * x.num) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hres _) (dvd_mul_right _ _)

lemma aux_inv (p : ℕ) (neg : Bool) (h : ℤ) (z : ProjectivePoint) :
    auxiliary p neg (-(sg neg * h)) (auxiliary p neg h z) = z := by
  have hs : (sg neg : ℚ) * (sg neg : ℚ) = 1 := by exact_mod_cast sg_mul_self neg
  have hs0 : (sg neg : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hs
    exact zero_ne_one hs
  cases z with
  | none =>
    rw [aux_none p neg h]
    by_cases h1 : (p : ℚ) * h = 0
    · rw [if_pos h1, aux_none, if_pos]
      push_cast
      linear_combination (-(sg neg : ℚ)) * h1
    · rw [if_neg h1, aux_some, if_pos]
      push_cast
      have : (p : ℚ) * -((sg neg : ℚ) * h) * ((sg neg : ℚ) / (p * h)) =
          -((sg neg : ℚ) * (sg neg : ℚ)) * ((p * h) / (p * h)) := by ring
      rw [this, div_self h1, hs]
      ring
  | some x =>
    rw [aux_some p neg h x]
    by_cases h1 : (p : ℚ) * h * x + 1 = 0
    · have hph : (p : ℚ) * h ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_add] at h1
        exact one_ne_zero h1
      have hden : (p : ℚ) * (((-(sg neg * h)) : ℤ) : ℚ) ≠ 0 := by
        push_cast
        have : (p : ℚ) * -((sg neg : ℚ) * h) = -(sg neg : ℚ) * ((p : ℚ) * h) := by ring
        rw [this]
        exact mul_ne_zero (neg_ne_zero.mpr hs0) hph
      rw [if_pos h1, aux_none, if_neg hden, Option.some.injEq, div_eq_iff hden]
      push_cast
      linear_combination (sg neg : ℚ) * h1
    · have hE : (p : ℚ) * (((-(sg neg * h)) : ℤ) : ℚ) * ((sg neg : ℚ) * x / ((p : ℚ) * h * x + 1))
          + 1 = 1 / ((p : ℚ) * h * x + 1) := by
        push_cast
        rw [eq_div_iff h1]
        have : (p : ℚ) * -((sg neg : ℚ) * h) * ((sg neg : ℚ) * x / ((p : ℚ) * h * x + 1)) =
            -((sg neg : ℚ) * (sg neg : ℚ)) * ((p : ℚ) * h * x) / ((p : ℚ) * h * x + 1) := by ring
        rw [this, hs, add_mul, div_mul_cancel₀ _ h1]
        ring
      have hE0 : 1 / ((p : ℚ) * h * x + 1) ≠ 0 := one_div_ne_zero h1
      rw [if_neg h1, aux_some, hE, if_neg hE0, Option.some.injEq, div_eq_iff hE0]
      have : (sg neg : ℚ) * ((sg neg : ℚ) * x / ((p : ℚ) * h * x + 1)) =
          ((sg neg : ℚ) * (sg neg : ℚ)) * x / ((p : ℚ) * h * x + 1) := by ring
      rw [this, hs]
      ring

end IntegerMatrixMortality.FixedImage.P2M_e5d70694

namespace IntegerMatrixMortality.FixedImage

open IntegerMatrixMortality.FixedImage.P2M_e5d70694 in
theorem _root_.solution
    (p : ℕ) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (c h : ℤ) (neg : Bool) :
      Set.BijOn (translate c) {z | Valid p z} {z | Valid p z} ∧
      Set.BijOn (translate c) {z | Error p z} {z | Error p z} ∧
      Set.BijOn (auxiliary p neg h) {z | Valid p z} {z | Valid p z} ∧
      Set.BijOn (auxiliary p neg h) {z | Error p z} {z | Error p z} ∧
      ∀ z e, HasResidue p z e →
        HasResidue p (auxiliary p neg h z) ((if neg then -1 else 1) * e) := by
  obtain ⟨t1, t2⟩ := bijOn_pair {z | Valid p z} (translate c) (translate (-c)) (tr_maps p c) (tr_maps p (-c)) (tr_inv c)
    (fun z => by simpa using tr_inv (-c) z)
  have hinv2 : ∀ z, auxiliary p neg h (auxiliary p neg (-(sg neg * h)) z) = z := by
    intro z
    have := aux_inv p neg (-(sg neg * h)) z
    have hh : -(sg neg * -(sg neg * h)) = h := by
      have := sg_mul_self neg
      linear_combination h * this
    rwa [hh] at this
  obtain ⟨a1, a2⟩ := bijOn_pair {z | Valid p z} (auxiliary p neg h)
    (auxiliary p neg (-(sg neg * h))) (aux_maps p neg h) (aux_maps p neg _) (aux_inv p neg h)
    hinv2
  exact ⟨t1, t2, a1, a2, fun z e hz => aux_res p hp neg h z e hz⟩

end IntegerMatrixMortality.FixedImage
