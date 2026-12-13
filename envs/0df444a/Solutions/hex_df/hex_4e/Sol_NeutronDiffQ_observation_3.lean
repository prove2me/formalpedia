-- Prove2me | solution 1 for NeutronDiffQ.observation_3
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-13T14:21:17.806321+00:00
-- url     : https://prove2.me/submissions/386c2194-73ba-4b48-8b4e-3744770e0c75

import Mathlib
import Definitions.hex_e9.hex_93.Def_NeutronDiffQ_Interp

open scoped Matrix
open NeutronDiffQ

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem tent (u : ℝ) : max 0 (1 - |u / 2|) =
    1 / 2 * max 0 (1 - |u + 1|) + max 0 (1 - |u|) + 1 / 2 * max 0 (1 - |u - 1|) := by
  rcases abs_cases (u / 2) with ⟨h1, g1⟩ | ⟨h1, g1⟩ <;>
  rcases abs_cases (u + 1) with ⟨h2, g2⟩ | ⟨h2, g2⟩ <;>
  rcases abs_cases u with ⟨h3, g3⟩ | ⟨h3, g3⟩ <;>
  rcases abs_cases (u - 1) with ⟨h4, g4⟩ | ⟨h4, g4⟩ <;>
  rw [h1, h2, h3, h4] <;>
  first
    | (exfalso; linarith)
    | (simp only [max_def]; split_ifs <;> linarith)

theorem hat_ref (n m : ℕ) (x : ℝ) : hat n (m + 1) x =
    1 / 2 * hat (2 * n) (2 * m + 1) x + hat (2 * n) (2 * m + 2) x +
      1 / 2 * hat (2 * n) (2 * m + 3) x := by
  have := tent (2 * n * x - 2 * m - 2)
  simp only [hat]
  push_cast
  convert this using 4 <;> ring_nf

theorem hat_node (K p q : ℕ) (hK : 0 < K) :
    hat K (q + 1) (((p : ℝ) + 1) / K) = if p = q then 1 else 0 := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  simp only [hat]
  rw [show (K : ℝ) * ((p + 1) / K) - ((q : ℕ) + 1 : ℕ) = (p : ℝ) - q by push_cast; field_simp; ring]
  split_ifs with h
  · subst h; simp
  · have h' : (p : ℝ) + 1 ≤ q ∨ (q : ℝ) + 1 ≤ p := by
      rcases Nat.lt_or_gt_of_ne h with h | h <;> [left; right] <;> exact_mod_cast h
    have : 1 ≤ |(p : ℝ) - q| := le_abs.2 (by rcases h' with h' | h' <;> [right; left] <;> linarith)
    exact max_eq_left (by linarith)

/-- A coarse hat is the fine-grid interpolant of itself. -/
theorem hat_interp (k : ℕ) : ∀ K m N : ℕ, m + 2 ≤ K → N = K * 2 ^ k → ∀ x : ℝ,
    ∑ p : Fin (N - 1), hat K (m + 1) (((p : ℕ) + 1 : ℝ) / N) * hat N ((p : ℕ) + 1) x =
      hat K (m + 1) x := by
  induction k with
  | zero =>
    intro K m N hm hN x
    subst hN
    simp only [pow_zero, mul_one, hat_node _ _ _ (by omega : 0 < K), ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨m, by omega⟩ (fun b _ hb => if_neg fun h => hb (Fin.ext h))
      (by simp)]
    simp
  | succ k ih =>
    intro K m N hm hN x
    have hA : ∑ p : Fin (N - 1), hat (2 * K) (2 * m + 1) (((p : ℕ) + 1 : ℝ) / N) *
        hat N ((p : ℕ) + 1) x = hat (2 * K) (2 * m + 1) x :=
      ih (2 * K) (2 * m) N (by omega) (by rw [hN]; ring) x
    have hB : ∑ p : Fin (N - 1), hat (2 * K) (2 * m + 2) (((p : ℕ) + 1 : ℝ) / N) *
        hat N ((p : ℕ) + 1) x = hat (2 * K) (2 * m + 2) x :=
      ih (2 * K) (2 * m + 1) N (by omega) (by rw [hN]; ring) x
    have hC : ∑ p : Fin (N - 1), hat (2 * K) (2 * m + 3) (((p : ℕ) + 1 : ℝ) / N) *
        hat N ((p : ℕ) + 1) x = hat (2 * K) (2 * m + 3) x :=
      ih (2 * K) (2 * m + 2) N (by omega) (by rw [hN]; ring) x
    simp only [hat_ref K m]
    rw [← hA, ← hB, ← hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring

theorem nodal_node (d N : ℕ) (hN : 0 < N) (m m' : Node d N) :
    nodal d N m (WithLp.toLp 2 fun i => ((m' i : ℕ) + 1 : ℝ) / N) = if m' = m then 1 else 0 := by
  simp only [nodal, hat_node _ _ _ hN, Finset.prod_boole]
  simp [funext_iff, Fin.ext_iff]

theorem interp_uniq (d l l' : ℕ) (I : Matrix (Node d (2 ^ l')) (Node d (2 ^ l)) ℝ)
    (hI : IsInterpolation d l l' I) (m' : Node d (2 ^ l')) (m : Node d (2 ^ l)) :
    I m' m = nodal d (2 ^ l) m (WithLp.toLp 2 fun i => ((m' i : ℕ) + 1 : ℝ) / (2 ^ l' : ℕ)) := by
  have hx : (WithLp.toLp 2 fun i => ((m' i : ℕ) + 1 : ℝ) / (2 ^ l' : ℕ) :
      EuclideanSpace ℝ (Fin d)) ∈ closedUnitCube d := by
    intro i
    have := (m' i).2
    have h1 : ((m' i : ℕ) + 1 : ℝ) ≤ (2 ^ l' : ℕ) := by
      exact_mod_cast (by omega : (m' i : ℕ) + 1 ≤ 2 ^ l')
    have h2 : (0 : ℝ) < (2 ^ l' : ℕ) := by positivity
    exact ⟨by positivity,
      by simpa using div_le_one_of_le₀ h1 h2.le⟩
  have := hI (Pi.single m 1) _ hx
  simp only [nodal_node _ _ (by positivity : 0 < 2 ^ l'), Matrix.mulVec_single, mul_one,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq'] at this
  simpa using this

theorem interp_spec (d l l' : ℕ) (h : l ≤ l') : IsInterpolation d l l' fun m' m =>
    nodal d (2 ^ l) m (WithLp.toLp 2 fun i => ((m' i : ℕ) + 1 : ℝ) / (2 ^ l' : ℕ)) := by
  intro u x _
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [mul_comm _ (u m), mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [nodal, ← Finset.prod_mul_distrib]
  refine (Fintype.prod_sum (fun i (p : Fin (2 ^ l' - 1)) =>
    hat (2 ^ l) ((m i : ℕ) + 1) (((p : ℕ) + 1 : ℝ) / (2 ^ l' : ℕ)) *
      hat (2 ^ l') ((p : ℕ) + 1) (x i))).symm.trans (Finset.prod_congr rfl fun i _ => ?_)
  exact hat_interp (l' - l) (2 ^ l) (m i) (2 ^ l') (by have := (m i).2; omega)
    (by rw [← pow_add, Nat.add_sub_cancel' h]) (x i)

theorem interp_eq (d l l' : ℕ) (h : l ≤ l') : interp d l l' = fun m' m =>
    nodal d (2 ^ l) m (WithLp.toLp 2 fun i => ((m' i : ℕ) + 1 : ℝ) / (2 ^ l' : ℕ)) := by
  have hex : ∃ I, IsInterpolation d l l' I := ⟨_, interp_spec d l l' h⟩
  rw [interp, dif_pos hex]
  ext m' m
  exact interp_uniq d l l' _ hex.choose_spec m' m

theorem interp_comp (d l l' l'' : ℕ) (h1 : l ≤ l') (h2 : l' ≤ l'') (x : Node d (2 ^ l''))
    (y : Node d (2 ^ l)) :
    ∑ z, interp d l' l'' x z * interp d l l' z y = interp d l l'' x y := by
  have := interp_spec d l l' h1 (Pi.single y 1)
    (WithLp.toLp 2 fun i => ((x i : ℕ) + 1 : ℝ) / (2 ^ l'' : ℕ)) (by
      intro i
      have := (x i).2
      have h1 : ((x i : ℕ) + 1 : ℝ) ≤ (2 ^ l'' : ℕ) := by
        exact_mod_cast (by omega : (x i : ℕ) + 1 ≤ 2 ^ l'')
      have h2 : (0 : ℝ) < (2 ^ l'' : ℕ) := by positivity
      exact ⟨by positivity, by simpa using div_le_one_of_le₀ h1 h2.le⟩)
  rw [interp_eq _ _ _ h2, interp_eq _ _ _ h1, interp_eq _ _ _ (h1.trans h2)]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using this

theorem solution (d L l l' l'' : ℕ) (hl : 1 ≤ l) (h1 : l < l') (h2 : l' < l'')
    (h3 : l'' ≤ L) :
    interpHat d L l' l'' * interpHat d L l l' = interpHat d L l l'' := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.mul_apply, interpHat, Fintype.sum_sigma]
  by_cases ha : (a : ℕ) + 1 = l''
  · by_cases hb : (b : ℕ) + 1 = l
    · subst ha hb
      have hc : (l' - 1 : ℕ) < L := by omega
      rw [Finset.sum_eq_single ⟨l' - 1, hc⟩]
      · have e : l' - 1 + 1 = l' := by omega
        simp only [e, and_true, if_true]
        exact interp_comp d _ _ _ (by omega) (by omega) x y
      · intro c _ hc'
        exact Finset.sum_eq_zero fun z _ => by
          rw [if_neg (fun h => hc' (Fin.ext (by simp; omega))), zero_mul]
      · simp
    · simp [hb]
  · simp [ha]
