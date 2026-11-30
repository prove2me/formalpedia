-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.phi_decode_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:24:19.341496+00:00
-- url     : https://prove2.me/submissions/47581fd4-ce63-40cf-ba3f-e7443a9b8d60

import Theorems.hex_40.hex_2a.Thm_NetworkEquilibriumCLS_LinearNash_phi_kkt_iff
import Theorems.hex_98.hex_5c.Thm_NetworkEquilibriumCLS_LinearNash_normalizeQ_kkt
import Theorems.hex_01.hex_e1.Thm_NetworkEquilibriumCLS_LinearNash_fractional_decode
import Theorems.hex_99.hex_32.Thm_NetworkEquilibriumCLS_LinearNash_boolean_decode

open NetworkEquilibriumCLS.LinearNash

namespace QBDecAux

theorem getD_ofFn {α : Type} {N : ℕ} (z : Fin N → α) (d : α) (k : ℕ) (hk : k < N) :
    (List.ofFn z).getD k d = z ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem coordIndex_val {m n : ℕ} (c : Coordinate m n) :
    (coordIndex c).val = c.1.val * (2 * m + 2) + blockOffset c.2 := rfl

end QBDecAux

open QBDecAux in
theorem solution : ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (p : Quadratic m) (h : BooleanPolynomial n) (z : Fin (n * (2 * m + 2)) → ℚ),
      QuadraticKKT (phiQuadratic p h) (fun k => (z k : ℝ)) →
      (∀ w, bilinearDecode m (List.ofFn z) = .inl w →
        ∃ w' : Fin m → ℚ, List.ofFn w' = w ∧ QuadraticKKT p (fun i => (w' i : ℝ))) ∧
      (∀ b, bilinearDecode m (List.ofFn z) = .inr b →
        ∃ b' : Fin n → Bool, List.ofFn b' = b ∧ BooleanLocalMin h (fun q => if b' q then 1 else 0)) := by
  intro m n hm hn p h z hkkt
  set v : Coordinate m n → ℝ := fun c => (z (coordIndex c) : ℝ) with hv
  have hF : FunctionKKT (potential (normalizeQ p) h) v :=
    ((phi_kkt_iff m n hm hn p h).2 (fun k => (z k : ℝ))).1 hkkt
  obtain ⟨hnorm, hnk⟩ := normalizeQ_kkt m p
  have hlen : (List.ofFn z).length / (2 * m + 2) = n := by
    rw [List.length_ofFn]; exact Nat.mul_div_cancel _ (by omega)
  -- reading flat entries
  have hread : ∀ (q : Fin n) (k : (Bool × Fin m) ⊕ Bool),
      (((List.ofFn z).getD (q.val * (2 * m + 2) + blockOffset k) 0 : ℚ) : ℝ) = v (q, k) := by
    intro q k
    rw [getD_ofFn z 0 (q.val * (2 * m + 2) + blockOffset k) (coordIndex (q, k)).isLt]
    rfl
  have hctrl : ∀ q : Fin n, ((flatControl m (List.ofFn z) q.val : ℚ) : ℝ) = controlAverage v q := by
    intro q
    have h1 := hread q (.inr false)
    have h2 := hread q (.inr true)
    simp only [blockOffset] at h1 h2
    simp only [flatControl, controlAverage, controlS, controlT, sIndex, tIndex, Rat.cast_div,
      Rat.cast_add, Rat.cast_ofNat, h1, ← h2, add_assoc]
  have hcube : ∀ q : Fin n, 0 ≤ controlAverage v q ∧ controlAverage v q ≤ 1 := by
    intro q
    have hs := hF.1 (sIndex q); have ht := hF.1 (tIndex q)
    simp only [controlAverage, controlS, controlT]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  refine ⟨fun w hw => ?_, fun b hb => ?_⟩
  · unfold bilinearDecode at hw
    simp only [hlen] at hw
    split at hw
    · rename_i q hq
      obtain ⟨hqp, hqmem⟩ := List.find?_some hq, List.mem_of_find?_eq_some hq
      have hqn : q < n := List.mem_range.1 hqmem
      simp only [decide_eq_true_eq] at hqp
      cases hw
      have hc := hctrl ⟨q, hqn⟩
      have h0 : 0 < controlAverage v ⟨q, hqn⟩ := by rw [← hc]; exact_mod_cast hqp.1
      have h1 : controlAverage v ⟨q, hqn⟩ < 1 := by rw [← hc]; exact_mod_cast hqp.2
      obtain ⟨-, -, hk⟩ := fractional_decode m n hm hn (normalizeQ p) h v hnorm hF ⟨q, hqn⟩ h0 h1
      refine ⟨fun i => ((List.ofFn z).getD (q * (2 * m + 2) + i.val) 0 +
        (List.ofFn z).getD (q * (2 * m + 2) + m + i.val) 0) / 2, ?_, ?_⟩
      · apply List.ext_getElem
        · simp
        · intro k h1 h2; simp
      · rw [← hnk]
        convert hk using 1
        funext i
        have ex := hread ⟨q, hqn⟩ (.inl (false, i))
        have ey := hread ⟨q, hqn⟩ (.inl (true, i))
        simp only [blockOffset] at ex ey
        rw [← add_assoc] at ey
        simp only [averageZ, copyX, copyY, xIndex, yIndex, Rat.cast_div, Rat.cast_add,
          Rat.cast_ofNat, ex, ey]
    · cases hw
  · unfold bilinearDecode at hb
    simp only [hlen] at hb
    split at hb
    · cases hb
    · rename_i hnone
      cases hb
      have hbool : ∀ q : Fin n, controlAverage v q = 0 ∨ controlAverage v q = 1 := by
        intro q
        have hq := List.find?_eq_none.1 hnone q.val (List.mem_range.2 q.isLt)
        simp only [decide_eq_true_eq, not_and, not_lt] at hq
        have hc := hctrl q
        obtain ⟨c0, c1⟩ := hcube q
        rcases lt_or_eq_of_le c0 with hlt | heq
        · right
          have : (flatControl m (List.ofFn z) q.val : ℝ) > 0 := by rw [hc]; exact hlt
          have h1 := hq (by exact_mod_cast this)
          have : (1 : ℝ) ≤ controlAverage v q := by rw [← hc]; exact_mod_cast h1
          linarith
        · left; exact heq.symm
      have hloc := boolean_decode m n hm hn (normalizeQ p) h v hnorm hF hbool
      refine ⟨fun q => decide (flatControl m (List.ofFn z) q.val = 1), ?_, ?_⟩
      · apply List.ext_getElem
        · simp
        · intro k h1 h2; simp
      · convert hloc using 1
        funext q
        have hc := hctrl q
        by_cases h1 : flatControl m (List.ofFn z) q.val = 1
        · simp only [h1, decide_true, if_true]
          rw [← hc, h1]; simp
        · simp only [h1, decide_false]
          rcases hbool q with h0 | h0
          · simp [h0]
          · exfalso; apply h1; exact_mod_cast (hc.trans h0)
