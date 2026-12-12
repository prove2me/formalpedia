-- Prove2me | solution 1 for SandpileSharpHessianExt.cylindrical_W1_sharpness_all_d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:40:44.241403+00:00
-- url     : https://prove2.me/submissions/8a2da901-fa33-468d-96e9-44630f29d466

import Mathlib
import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem sumFin_eq (n : Nat) (f : Fin n → Int) : sumFin n f = ∑ k : Fin n, f k := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [Fin.sum_univ_castSucc, sumFin, ih]; rfl

theorem cyl_lap {d : Nat} (i j : Fin d) (hij : i ≠ j) (f : Int × Int → Int) (x : Fin d → Int) :
    discLapD (cylLift i j f) x = discLap2D f (x i, x j) := by
  unfold discLapD neighborSum
  rw [sumFin_eq]
  have key : ∀ k : Fin d, (cylLift i j f (addBasis x k 1) + cylLift i j f (addBasis x k (-1)))
      = (if k = i then f (x i + 1, x j) + f (x i - 1, x j)
         else if k = j then f (x i, x j + 1) + f (x i, x j - 1) else 2 * f (x i, x j)) := by
    intro k
    unfold cylLift addBasis
    by_cases hki : k = i
    · subst hki; simp [hij.symm, sub_eq_add_neg]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, hij, Ne.symm hki, sub_eq_add_neg]
      · simp [hki, hkj, Ne.symm hki, Ne.symm hkj]; ring
  simp_rw [key]
  have hsplit : ∀ g : Fin d → Int, ∑ k, g k = g i + g j + ∑ k ∈ (Finset.univ.erase i).erase j, g k := by
    intro g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
    ring
  rw [hsplit]
  have h2 : ∑ k ∈ (Finset.univ.erase i).erase j, (if k = i then f (x i + 1, x j) + f (x i - 1, x j)
         else if k = j then f (x i, x j + 1) + f (x i, x j - 1) else 2 * f (x i, x j))
      = ((d : Int) - 2) * (2 * f (x i, x j)) := by
    rw [Finset.sum_congr rfl (g := fun _ => 2 * f (x i, x j))]
    · simp [Finset.card_erase_of_mem, Finset.mem_erase, hij.symm]
      have : 2 ≤ d := by
        have := Fin.pos_iff_nonempty.2 ⟨i⟩
        have hi := i.2; have hj := j.2
        by_contra h; push_neg at h
        apply hij; ext; omega
      omega
    · intro k hk
      simp [Finset.mem_erase] at hk
      simp [hk.2, hk.1]
  rw [h2]
  simp [hij, hij.symm, discLap2D, cylLift]
  ring

theorem solution
    {d : Nat} (i j : Fin d) (hij : i ≠ j) :
    let fW1 : Int × Int → Int := fun p => gW1 p.1 p.2
    let g_d : (Fin d → Int) → Int := cylLift i j fW1
    (g_d (zeroVec d) = 0) ∧
    (∀ x : Fin d → Int, x i * x i + x j * x j ≤ 1 → discLapD g_d x ≤ 0) ∧
    (∀ x : Fin d → Int, x i * x i + x j * x j ≤ 4 →
      -4 * x i * x i - 10 * x i * x j - 4 * x j * x j ≤ 16 * g_d x) := by
  intro fW1 g_d
  refine ⟨by simp [g_d, cylLift, zeroVec, fW1]; decide, ?_, ?_⟩
  · intro x hx
    have : g_d = cylLift i j fW1 := rfl
    rw [this, cyl_lap i j hij]
    have h1 : x i ≤ 1 := by nlinarith
    have h2 : -1 ≤ x i := by nlinarith
    have h3 : x j ≤ 1 := by nlinarith
    have h4 : -1 ≤ x j := by nlinarith
    generalize x i = a at *
    generalize x j = b at *
    interval_cases a <;> interval_cases b <;> first | omega | (simp at hx; done) | (simp only [discLap2D, fW1, gW1, intEq, intLe]; decide)
  · intro x hx
    have h1 : x i ≤ 2 := by nlinarith
    have h2 : -2 ≤ x i := by nlinarith
    have h3 : x j ≤ 2 := by nlinarith
    have h4 : -2 ≤ x j := by nlinarith
    show _ ≤ 16 * cylLift i j fW1 x
    unfold cylLift
    generalize x i = a at *
    generalize x j = b at *
    interval_cases a <;> interval_cases b <;> first | omega | (simp only [fW1, gW1, intEq, intLe]; decide)
