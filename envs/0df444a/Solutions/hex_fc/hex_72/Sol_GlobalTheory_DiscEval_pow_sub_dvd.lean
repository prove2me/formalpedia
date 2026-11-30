-- Prove2me | solution 1 for GlobalTheory.DiscEval.pow_sub_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:55:08.15574+00:00
-- url     : https://prove2.me/submissions/6e683b6e-a9d4-493c-8424-552509d90899

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}
namespace GlobalTheory.DiscEval
theorem _root_.solution (u : PowerSeries A) {x y d : C} {n : ℕ} (hx : d ∣ x ^ n)
    (hy : d ∣ y - ∑ j ∈ range n, o (coeff j u) * x ^ j) (k : ℕ) :
    d ∣ y ^ k - ∑ j ∈ range n, o (coeff j (u ^ k)) * x ^ j := by
  have e : ∀ v : PowerSeries A, ∑ j ∈ range n, o (coeff j v) * x ^ j = Polynomial.eval₂RingHom o x (trunc n v) :=
    fun v => (eval₂_trunc_eq_sum_range x o n v).symm
  rw [e] at hy ⊢
  have h1 : Polynomial.X ^ n ∣ trunc n u ^ k - trunc n (u ^ k) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    rw [Polynomial.coeff_sub, ← trunc_trunc_pow, coeff_trunc, if_pos hj, ← Polynomial.coe_pow,
      Polynomial.coeff_coe, sub_self]
  have h2 := map_dvd (Polynomial.eval₂RingHom o x) h1
  rw [map_pow, map_sub, map_pow, show Polynomial.eval₂RingHom o x Polynomial.X = x from
    Polynomial.eval₂_X o x] at h2
  have := dvd_add (hy.trans (sub_dvd_pow_sub_pow _ _ k)) (hx.trans h2)
  rwa [sub_add_sub_cancel] at this
end GlobalTheory.DiscEval
