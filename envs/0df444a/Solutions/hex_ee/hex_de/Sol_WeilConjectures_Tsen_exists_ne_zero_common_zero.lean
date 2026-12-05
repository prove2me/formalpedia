-- Prove2me | solution 1 for WeilConjectures.Tsen.exists_ne_zero_common_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:52:09.604982+00:00
-- url     : https://prove2.me/submissions/0733492b-7a0b-426f-b57d-50add754485a

import Mathlib
import Definitions.hex_32.hex_dc.Def_WeilConjectures_Tsen_CommonZero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Tsen.exists_ne_zero_common_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open MvPolynomial

namespace WeilConjectures.Tsen

variable {k : Type} [Field k] {N : ℕ}

/-- Fewer homogeneous forms than variables have a common nonzero zero over an algebraically closed field -/
theorem _root_.solution [IsAlgClosed k] {R : ℕ} (f : Fin R → MvPolynomial (Fin N) k)
    (hf : ∀ i, ∃ d, 0 < d ∧ (f i).IsHomogeneous d) (hR : R < N) :
    ∃ x : Fin N → k, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  let s : Finset (MvPolynomial (Fin N) k) := Finset.univ.image f
  let I := Ideal.span (s : Set (MvPolynomial (Fin N) k))
  let m := RingHom.ker (constantCoeff (σ := Fin N) (R := k))
  have hgen0 : ∀ i, constantCoeff (f i) = 0 := fun i ↦ by
    obtain ⟨d, hd, hh⟩ := hf i
    rw [constantCoeff_eq]
    exact hh.coeff_eq_zero (by simp; omega)
  have hzl : zeroLocus k I = {0} := by
    ext x
    rw [mem_zeroLocus_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hx0
      obtain ⟨i, hi⟩ := hcon x hx0
      apply hi
      rw [← coe_aeval_eq_eval]
      exact hx (f i) (Ideal.subset_span (by simp [s]))
    · rintro rfl p hp
      refine Submodule.span_induction (p := fun p _ ↦ aeval (0 : Fin N → k) p = 0) ?_ ?_ ?_ ?_ hp
      · intro q hq
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
        rw [MvPolynomial.aeval_zero]
        simp [hgen0 i]
      · simp
      · intro a b _ _ ha hb
        rw [map_add, ha, hb, add_zero]
      · intro a b _ hb
        rw [smul_eq_mul, map_mul, hb, mul_zero]
  have hvan : vanishingIdeal k ({0} : Set (Fin N → k)) = m := by
    ext p
    rw [mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_zero, RingHom.mem_ker]
    simp
  have hrad : I.radical = m := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), hzl, hvan]
  have hmprime : m.IsPrime := RingHom.ker_isPrime _
  have hmin : m ∈ I.minimalPrimes := by
    refine ⟨⟨hmprime, hrad ▸ Ideal.le_radical⟩, fun q hq _ ↦ ?_⟩
    rw [← hrad]
    exact (Ideal.IsPrime.radical_le_iff hq.1).2 hq.2
  have hK := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hcard : s.card ≤ R := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin R))) (f := f)
  have hle := (le_height_ker_constantCoeff (k := k) (N := N)).trans hK
  have : (N : ℕ∞) ≤ R := hle.trans (by exact_mod_cast hcard)
  exact absurd (by exact_mod_cast this : N ≤ R) (by omega)

end WeilConjectures.Tsen
end

end
