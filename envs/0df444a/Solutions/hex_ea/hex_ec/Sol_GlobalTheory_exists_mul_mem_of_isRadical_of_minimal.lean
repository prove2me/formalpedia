-- Prove2me | solution 1 for GlobalTheory.exists_mul_mem_of_isRadical_of_minimal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:50:02.261619+00:00
-- url     : https://prove2.me/submissions/ddd7388a-5852-4d99-81cd-b136c0e6d9c1

import Mathlib
import Definitions.hex_0b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedIdealMapMaximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {B : Type} [CommRing B] (P J : Ideal B) [P.IsPrime]
    (hrad : J.IsRadical) (hmin : ∀ P' : Ideal B, P'.IsPrime → J ≤ P' → P' ≤ P → P' = P)
    (x : B) (hx : x ∈ P) : ∃ s ∉ P, s * x ∈ J := by
  by_contra hcon
  push_neg at hcon
  let M : Submonoid B := P.primeCompl ⊔ Submonoid.powers x
  have hdisj : Disjoint (J : Set B) M := by
    rw [Set.disjoint_left]
    intro y hyJ hyM
    obtain ⟨a, ha, b, hb, rfl⟩ := Submonoid.mem_sup.1 hyM
    obtain ⟨n, rfl⟩ := hb
    apply hcon a ha
    apply hrad
    refine ⟨n + 1, ?_⟩
    have : (a * x) ^ (n + 1) = (a ^ n * x) * (a * x ^ n) := by ring
    rw [this]
    exact J.mul_mem_left _ hyJ
  obtain ⟨P', hP', hJP', hdisj'⟩ := Ideal.exists_le_prime_disjoint J M hdisj
  have hle : P' ≤ P := by
    intro y hy
    by_contra hyP
    exact Set.disjoint_left.1 hdisj' hy (Submonoid.mem_sup_left (show y ∈ P.primeCompl from hyP))
  have hPP := hmin P' hP' hJP' hle
  subst hPP
  exact Set.disjoint_left.1 hdisj' hx (Submonoid.mem_sup_right (Submonoid.mem_powers x))
end GlobalTheory
