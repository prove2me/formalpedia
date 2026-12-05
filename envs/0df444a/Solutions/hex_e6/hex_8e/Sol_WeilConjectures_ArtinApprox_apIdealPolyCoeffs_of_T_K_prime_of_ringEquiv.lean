-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.apIdealPolyCoeffs_of_T_K_prime_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:11:52.272792+00:00
-- url     : https://prove2.me/submissions/8f59b33d-ce5c-4e51-8880-7b86c1d45ae3

import Mathlib
import Definitions.hex_ce.hex_e6.Def_WeilConjectures_ArtinApprox_AlgPSHeavy3
import Definitions.hex_ce.hex_79.Def_WeilConjectures_ArtinApprox_AlgPSHeavy4
import Definitions.hex_93.hex_b6.Def_WeilConjectures_ArtinApprox_AlgPSHeavy6
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization
import Theorems.hex_29.hex_25.Thm_WeilConjectures_ArtinApprox_mem_maximalIdeal_pow_of_toMvPowerSeries_mem
import Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
import Theorems.hex_98.hex_37.Thm_WeilConjectures_Etale_Henselization_henselianRing_of_ringEquiv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.apIdealPolyCoeffs_of_T_K_prime_of_ringEquiv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section Coeffs

variable {K : Type u} [Field K] {n N : ℕ}

variable (K n)

variable {K n}

/-- `T_K'` gives approximation in $K\langle x\rangle$ through a completion isomorphism -/
theorem _root_.solution (h : T_K' K n)
    (e : AlgPSCompletion K n ≃+* MvPowerSeries (Fin n) K)
    (he : ∀ a, e (algebraMap _ _ a) = toMvPowerSeries K n a) : APIdealPolyCoeffs K n := by
  intro N r f ŷ hf c
  have he' : (e : AlgPSCompletion K n →+* MvPowerSeries (Fin n) K).comp
      (algebraMap (AlgPS K n) (AlgPSCompletion K n)) =
      (toMvPowerSeries K n : AlgPS K n →+* MvPowerSeries (Fin n) K) := RingHom.ext he
  have hφ : ((e : AlgPSCompletion K n →+* MvPowerSeries (Fin n) K).comp
      (algebraMap (AlgPS K n) (AlgPSCompletion K n))).comp
        (algebraMap (MvPolynomial (Fin n) K) (AlgPS K n)) =
      algebraMap (MvPolynomial (Fin n) K) (MvPowerSeries (Fin n) K) := by
    rw [he']
    exact (toMvPowerSeries K n).comp_algebraMap
  have key : ∀ p : MvPolynomial (Fin N) (MvPolynomial (Fin n) K),
      e (aeval ŷ (p.map (algebraMap (MvPolynomial (Fin n) K) (AlgPS K n)))) =
        aeval (fun j ↦ e (ŷ j)) p := by
    intro p
    rw [aeval_def, eval₂_map, ← RingHom.coe_coe e, hom_eval₂, aeval_def, ← RingHom.comp_assoc,
      hφ]
  obtain ⟨y, hy, hc⟩ := exists_approx_of_T_K' K n h f (fun j ↦ e (ŷ j))
    (fun i ↦ by rw [← key, hf i, map_zero]) c
  refine ⟨y, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [aeval_map_algebraMap]
    exact hy i
  · have h1 : e (algebraMap (AlgPS K n) (AlgPSCompletion K n) (y j) - ŷ j) ∈
        ((maximalIdeal (AlgPS K n) ^ c).map (algebraMap (AlgPS K n) (AlgPSCompletion K n))).map
          (e : AlgPSCompletion K n →+* MvPowerSeries (Fin n) K) := by
      rw [Ideal.map_map, he', Ideal.map_coe, map_maximalIdeal_pow, map_sub, he]
      exact hc j
    rw [Ideal.map_coe] at h1
    obtain ⟨x, hx, hxe⟩ := (Ideal.mem_map_of_equiv e _).mp h1
    rwa [← e.injective hxe]

end Coeffs

end WeilConjectures.ArtinApprox
end

end
