-- Prove2me | solution 1 for GlobalTheory.DiscEval.coeff_pow_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:56:00.240803+00:00
-- url     : https://prove2.me/submissions/8e20980f-dad6-42d5-8c2f-835f2f24127f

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
theorem _root_.solution {u : PowerSeries K} (hu : constantCoeff u = 0) {m k : ℕ} (h : k < m) :
    coeff k (u ^ m) = 0 := by
  obtain ⟨v, rfl⟩ := X_dvd_iff.2 hu
  rw [mul_pow, coeff_X_pow_mul', if_neg (by omega)]
end GlobalTheory.DiscEval
