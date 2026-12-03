-- Prove2me | solution 1 for QuantumLTF.Example.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:47:22.860153+00:00
-- url     : https://prove2.me/submissions/f31ce4ad-267b-4752-9092-ea45c8048b7f

import Mathlib
import Definitions.hex_2a.hex_83.Def_QuantumLTF_Example_LowerModel

open scoped BigOperators
open QuantumLTF.Example

theorem solution :
    ∀ m : ℕ, 1 ≤ m → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      ∀ P : SignString m → PMF (SignString m),
        (∀ z i, pmfTV (P z) (P (Function.update z i (!(z i)))) ≤ α) →
        (1 / (2 : ℝ) ^ m) * ∑ z : SignString m, ∑ zh : SignString m,
          (P z zh).toReal * hamming z zh ≥ (m : ℝ) / 2 * (1 - α) := by
  classical
  intro m _ α _ _ P hTV
  let flip (i : Fin m) (z : SignString m) := Function.update z i (!(z i))
  have hf (i : Fin m) : Function.Involutive (flip i) := by
    intro z
    funext j
    by_cases h : j = i
    · subst j
      simp [flip]
    · simp [flip, Function.update_of_ne h]
  let e (i : Fin m) : SignString m ≃ SignString m :=
    ⟨flip i, flip i, hf i, hf i⟩
  let p (z x : SignString m) := (P z x).toReal
  let err (i : Fin m) (z x : SignString m) : ℝ := if z i = x i then 0 else p z x
  have mass (z : SignString m) : ∑ x, p z x = 1 := by
    change ∑ x, (P z x).toReal = 1
    have hs : (∑ x : SignString m, P z x) = 1 := by
      simpa only [tsum_fintype] using (P z).tsum_coe
    rw [← ENNReal.toReal_sum (fun x _ => (P z).apply_ne_top x), hs, ENNReal.toReal_one]
  have pointwise (i : Fin m) (z x : SignString m) :
      (p z x + p (flip i z) x - |p z x - p (flip i z) x|) / 2 ≤
        err i z x + err i (flip i z) x := by
    have hu := le_abs_self (p z x - p (flip i z) x)
    have hl := neg_le_abs (p z x - p (flip i z) x)
    have hb : flip i z i = !(z i) := by simp [flip]
    unfold err
    rw [hb]
    cases hz : z i <;> cases hx : x i <;> simp [hz, hx] <;> linarith
  have edge (i : Fin m) (z : SignString m) :
      1 - α ≤ (∑ x, err i z x) + ∑ x, err i (flip i z) x := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pointwise i z x)
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mass z, mass (flip i z), Finset.sum_add_distrib] at h
    have hv : (1 / 2 : ℝ) * (∑ x, |p z x - p (flip i z) x|) ≤ α := hTV z i
    linarith
  have cube : (Fintype.card (SignString m) : ℝ) = (2 : ℝ) ^ m := by
    simp [SignString, Fintype.card_fun]
  have coord (i : Fin m) :
      (2 : ℝ) ^ m * (1 - α) ≤ 2 * ∑ z, ∑ x, err i z x := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (SignString m)))
      (fun z _ => edge i z)
    rw [Finset.sum_add_distrib] at h
    have he : (∑ z, ∑ x, err i (flip i z) x) = ∑ z, ∑ x, err i z x :=
      (e i).sum_comp (fun z => ∑ x, err i z x)
    rw [he] at h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cube] at h
    linarith only [h]
  have expand (z x : SignString m) :
      p z x * (hamming z x : ℝ) = ∑ i, err i z x := by
    have hh : (hamming z x : ℝ) = ∑ i : Fin m, if z i = x i then (0 : ℝ) else 1 := by
      unfold hamming
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : z i = x i <;> simp [h]
    rw [hh, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : z i = x i <;> simp [err, h]
  change (1 / (2 : ℝ) ^ m) * (∑ z, ∑ x, p z x * (hamming z x : ℝ)) ≥ _
  simp_rw [expand]
  have reorder :
      (∑ z : SignString m, ∑ x : SignString m, ∑ i : Fin m, err i z x) =
        ∑ i : Fin m, ∑ z : SignString m, ∑ x : SignString m, err i z x := by
    calc
      _ = ∑ z : SignString m, ∑ i : Fin m, ∑ x : SignString m, err i z x :=
        Finset.sum_congr rfl (fun z _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [reorder]
  have halfCoord (i : Fin m) :
      ((2 : ℝ) ^ m * (1 - α)) / 2 ≤ ∑ z, ∑ x, err i z x := by
    linarith only [coord i]
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => halfCoord i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  have hpos : 0 < (2 : ℝ) ^ m := by positivity
  rw [one_div, ← div_eq_inv_mul]
  apply (le_div_iff₀ hpos).2
  convert total using 1 <;> ring
